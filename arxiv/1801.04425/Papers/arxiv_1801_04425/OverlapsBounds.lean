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

public import Papers.arxiv_1801_04425.OverlapsAlgorithm

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 6: Average-Case Complexity Bounds for `thm:ove`

This module completes the proof of Theorem `thm:ove` (`main.tex:485-487`) under both Levenshtein
edit distance (`theorem_ove_edit`) and Hamming distance (`theorem_ove_hamming`), proving
`O(n * (c^k / k!) * log^k n * log log n)` average-case time and `O(n)` worst-case extra space.
-/

public section

namespace Papers.arxiv_1801_04425

section OverlapsMainTheorems

private theorem list_sum_flatMap {α : Type*} (ls : List α) (f : α → List ℕ) :
    (ls.flatMap f).sum = (ls.map fun x => (f x).sum).sum := by
  induction ls with
  | nil => simp
  | cons a as ih => simp [ih]

/-- Theorem `thm:ove` under Levenshtein edit distance (`main.tex:485-487`):
for any partition of `n ≥ 4` into positive string lengths `lens` (`lens.sum = n`) and
`1 ≤ k ≤ log_2 n / log_2(log_2 n)`, `solveOverlapsEdit` deterministically computes exact
`maxOverlapEdit k S a` for every string `a < lens.length` in `O(n)` worst-case extra space and
`O(n * (c^k / k!) * log^k n * log log n)` average-case time. -/
theorem theorem_ove_edit {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cs > (0 : ℝ), ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n k : ℕ} {lens : List ℕ}, 4 ≤ n → lens.sum = n → (∀ l ∈ lens, 1 ≤ l) → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        let lam := Nat.ceil (α * Real.logb σ n)
        let W := Nat.clog 2 (σ + 1) * (lam + k)
        (∀ (w : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))),
          let S := splitByLengths lens (toWord w)
          let r := solveOverlapsEdit σ k lam S seed
          (∃ hlen : r.overlapsArr.length = lens.length,
            ∀ a (ha : a < lens.length),
              r.overlapsArr[a]'(hlen ▸ ha) = maxOverlapEdit k S a) ∧
          (r.extraSpace : ℝ) ≤ Cs * (n : ℝ)) ∧
        jointExpect σ n W (fun w seed =>
            ((solveOverlapsEdit σ k lam (splitByLengths lens (toWord w)) seed).steps : ℝ)) ≤
          Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) *
            (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨α, hα, hdecay⟩ := expected_longOverlapTriples_edit_decay (σ := σ) hσ 4
  set b := Nat.clog 2 (σ + 1)
  have hb : 1 ≤ b := Nat.clog_pos (by norm_num) (by omega)
  set CW : ℝ := (b : ℝ) * (α + 2)
  have hCW : 1 ≤ CW := by
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have h1 : (1 : ℝ) * 1 ≤ (b : ℝ) * (α + 2) :=
      mul_le_mul hbR (by linarith) (by norm_num) (by positivity)
    dsimp only [CW]; linarith
  set P0 : ℕ := Nat.ceil CW + 1
  set CQ : ℝ := 5 * Real.logb 2 (CW + 1) + 20
  have hCQ_pos : 0 < CQ := by
    have : 0 ≤ Real.logb 2 (CW + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  set c : ℝ := 3 * (σ : ℝ) * (α + 2)
  have hc_ge1 : (1 : ℝ) ≤ c := by
    have hσR : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
    have h1 : (6 : ℝ) * 1 ≤ (3 * (σ : ℝ)) * (α + 2) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
    dsimp only [c]; linarith
  set Cbase : ℝ := 12 * (P0 : ℝ) + 62 * CW + 65
  set Cs : ℝ := 25 * CW + 45
  set Ct : ℝ := Cbase + CQ + 28
  refine ⟨c, by linarith, Ct, by positivity, Cs, by positivity, α, hα, ?_⟩
  intro n k lens hn hsum hpos hk hk_le
  dsimp only
  let lam := Nat.ceil (α * Real.logb σ n)
  let lam' := lam + k
  let W := b * lam'
  have hm_le : lens.length ≤ n := by rw [← hsum]; exact length_le_sum_of_pos hpos
  have hlogn : (2 : ℝ) ≤ Real.logb 2 n := two_le_logb_two hn
  have hloglog : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := one_le_loglog_two hn
  have hlogσ_pos : 0 < Real.logb σ n := by
    have hσ_gt1 : (1 : ℝ) < σ := by exact_mod_cast (by omega : 1 < σ)
    exact Real.logb_pos hσ_gt1 (by exact_mod_cast (by omega : 1 < n))
  have hlam_pos : 1 ≤ lam := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have h1 : α * Real.logb σ n ≤ 0 := by
      have := Nat.le_ceil (α * Real.logb σ n); simpa [lam, h0] using this
    have h2 : 0 < α * Real.logb σ n := mul_pos (by linarith) hlogσ_pos
    linarith)
  have hlam'_pos : 1 ≤ lam' := by omega
  have hW_pos : 1 ≤ W := Nat.mul_pos hb hlam'_pos
  have hreg := regime_factorial_domination hn hk hk_le
  have hlam_le : (lam : ℝ) ≤ (α + 1) * Real.logb 2 n := by
    have h1 := (Nat.ceil_lt_add_one (a := α * Real.logb σ n) (by positivity)).le
    have h2 : Real.logb σ n ≤ Real.logb 2 n := logb_sigma_le_logb_two hσ hn
    have h3 : α * Real.logb σ n ≤ α * Real.logb 2 n := mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hlam'_le : (lam' : ℝ) ≤ (α + 2) * Real.logb 2 n := by
    have : (lam' : ℝ) = (lam : ℝ) + (k : ℝ) := by simp [lam']
    linarith [hreg.1]
  have hW_le : (W : ℝ) ≤ CW * Real.logb 2 n := by
    have : (W : ℝ) = (b : ℝ) * (lam' : ℝ) := by simp [W]
    rw [this]; dsimp only [CW]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlam'_le (by positivity)
  have hW_le_n : (W : ℝ) ≤ CW * (n : ℝ) :=
    hW_le.trans (mul_le_mul_of_nonneg_left (logb_two_le_self hn) (by linarith))
  have hk_le_n : k ≤ n := by exact_mod_cast (hreg.1.trans (logb_two_le_self hn))
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hdom_ge1 : (1 : ℝ) ≤ (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
      Real.logb 2 (Real.logb 2 n) := by
    have hck : (1 : ℝ) ≤ c ^ k := one_le_pow₀ hc_ge1
    have h1 : (1 : ℝ) ≤ (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by
      rw [show (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k =
        c ^ k * ((Real.logb 2 n) ^ k / (k.factorial : ℝ)) by ring]
      exact one_le_mul_of_one_le_of_one_le hck hreg.2
    exact one_le_mul_of_one_le_of_one_le h1 hloglog
  have hS_lens : ∀ w : Fin n → Fin σ,
      (splitByLengths lens (toWord w)).length = lens.length ∧
      ((splitByLengths lens (toWord w)).map List.length).sum = n := by
    intro w
    refine ⟨splitByLengths_length lens (toWord w), ?_⟩
    rw [splitByLengths_map_length lens (toWord w) (by rw [length_toWord]; omega), hsum]
  constructor
  · intro w seed
    let S := splitByLengths lens (toWord w)
    have hsp := solveOverlapsEdit_spec (k := k) (by omega) hlam_pos S seed
    have hSlen : S.length = lens.length := (hS_lens w).1
    refine ⟨by simpa [hSlen] using hsp, ?_⟩
    let sorted := buildSortedPacked σ lam' S
    let trie := buildYFastTrie W sorted seed
    have hsorted_sz : sorted.size = S.length := buildSortedPacked_size σ lam' S
    have htrie := buildYFastTrie_buildSteps_and_space_le hW_pos sorted
      (buildSortedPacked_sorted σ lam' S) seed
    have hsp_trie : trie.wordSpace ≤ 20 * n + 25 * W + 28 := by
      have := htrie.2; rw [hsorted_sz] at this; dsimp only [trie]; omega
    have hsp_rad : radixSortSpace (max S.length 2) S.length ≤ 3 * n :=
      radixSortSpace_max_le (by omega) (by omega)
    have hlv : landauVishkinSpace k ≤ 2 * n + 1 := landauVishkinSpace_le_of_le hk_le_n
    have hnat : (solveOverlapsEdit σ k lam S seed).extraSpace ≤ 24 * n + 25 * W + 41 := by
      rw [solveOverlapsEdit_extraSpace_eq]
      dsimp only [trie, sorted, W, lam', b] at hsp_trie ⊢
      exact max_le (by omega) (by omega)
    have hR : ((solveOverlapsEdit σ k lam S seed).extraSpace : ℝ) ≤
        24 * (n : ℝ) + 25 * (W : ℝ) + 41 := by exact_mod_cast hnat
    dsimp only [Cs]; linarith
  · let qlist (w : Fin n → Fin σ) : List (ℕ × EditNeighbor σ) :=
      let S := splitByLengths lens (toWord w)
      (List.range S.length).flatMap fun a =>
        (List.range (S.getD a []).length).flatMap fun p =>
          (editBall k (((S.getD a []).drop p).take lam)).map fun nb => (a, nb)
    let qcost (w : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))) (anb : ℕ × EditNeighbor σ) : ℝ :=
      let S := splitByLengths lens (toWord w)
      let sorted := buildSortedPacked σ lam' S
      let rankOf := buildRankOf S.length sorted
      let trie := buildYFastTrie W sorted seed
      let redir := buildRedirectTable S.length {rankOf.getD anb.1 0}
      ((queryBestOutside σ lam' sorted trie seed redir anb.2.word).2 : ℝ)
    have hqlist_len : ∀ w : Fin n → Fin σ,
        ((qlist w).length : ℝ) ≤ (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by
      intro w
      let S := splitByLengths lens (toWord w)
      let posList : List (ℕ × ℕ) := (List.range S.length).flatMap fun a =>
        (List.range (S.getD a []).length).map fun p => (a, p)
      have hpos_len : posList.length = n := by
        simpa [posList, S, (hS_lens w).2] using total_positions_list_length S
      have hq_len : (qlist w).length =
          (posList.map fun ap =>
            (editBall k (((S.getD ap.1 []).drop ap.2).take lam)).length).sum := by
        simp only [qlist, posList, List.length_flatMap, List.map_flatMap, list_sum_flatMap,
          List.map_map, Function.comp_def, List.length_map]
        rfl
      have hsum_nat : (qlist w).length * k.factorial ≤ n * (3 * σ * (lam + k)) ^ k := by
        rw [hq_len, ← hpos_len]
        refine flatMap_ball_sum_le posList _ _ fun ap _ => ?_
        have h1 := editBall_length_factorial_le (by omega : 1 ≤ σ) k
          (((S.getD ap.1 []).drop ap.2).take lam)
        have htk : (((S.getD ap.1 []).drop ap.2).take lam).length ≤ lam := List.length_take_le _ _
        exact h1.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) k)
      have hbase_le : (3 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))) ≤ c * Real.logb 2 n := by
        have hsum_lk : (lam : ℝ) + (k : ℝ) ≤ (α + 2) * Real.logb 2 n := by
          linarith [hlam_le, hreg.1]
        calc
          3 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))
              ≤ 3 * (σ : ℝ) * ((α + 2) * Real.logb 2 n) :=
            mul_le_mul_of_nonneg_left hsum_lk (by positivity)
          _ = c * Real.logb 2 n := by dsimp only [c]; ring
      have hsumR : ((qlist w).length : ℝ) * (k.factorial : ℝ) ≤
          (n : ℝ) * (c * Real.logb 2 n) ^ k := by
        have h1 : ((qlist w).length : ℝ) * (k.factorial : ℝ) ≤
            (n : ℝ) * (3 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))) ^ k := by exact_mod_cast hsum_nat
        exact h1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hbase_le k) (by positivity))
      rw [mul_pow] at hsumR
      calc
        ((qlist w).length : ℝ)
            ≤ (n : ℝ) * (c ^ k * (Real.logb 2 n) ^ k) / (k.factorial : ℝ) :=
          (le_div_iff₀ (by positivity)).mpr hsumR
        _ = (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by ring
    have hstep_le : ∀ (w : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))),
        ((solveOverlapsEdit σ k lam (splitByLengths lens (toWord w)) seed).steps : ℝ) ≤
          (Cbase * (n : ℝ) + ((qlist w).map (qcost w seed)).sum) +
            (longOverlapTriplesEdit lens k lam w : ℝ) * (7 * (n : ℝ) ^ 4) := by
      intro w seed
      let S := splitByLengths lens (toWord w)
      have hSlen : S.length = lens.length := (hS_lens w).1
      have hStot : (S.map List.length).sum = n := (hS_lens w).2
      let sorted := buildSortedPacked σ lam' S
      let rankOf := buildRankOf S.length sorted
      let trie := buildYFastTrie W sorted seed
      have hsorted_sz : sorted.size = S.length := buildSortedPacked_size σ lam' S
      have htrie := buildYFastTrie_buildSteps_and_space_le hW_pos sorted
        (buildSortedPacked_sorted σ lam' S) seed
      have hrad_le := radixSortSteps_le_linear hn (by omega : S.length ≤ n) hCW hW_le
      have ht_b : trie.buildSteps ≤ 28 * n + 40 * W + 40 := by
        have := htrie.1; rw [hsorted_sz] at this; dsimp only [trie]; omega
      let F := S.length * (landauVishkinLceQueries k * (n + 1)) + 1
      have hperStr_le : ∀ a (ha : a < S.length),
          (queryOverlapEditStr σ k lam S sorted rankOf trie seed a).2 ≤
            9 + (S.getD a []).length +
            ((List.range (S.getD a []).length).flatMap fun p =>
              (editBall k (((S.getD a []).drop p).take lam)).map fun nb =>
                (queryBestOutside σ lam' sorted trie seed
                  (buildRedirectTable S.length {rankOf.getD a 0}) nb.word).2).sum +
            ((List.range (S.getD a []).length).filter fun p =>
              decide (∃ b < S.length, b ≠ a ∧
                lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b []))).length * F := by
        intro a ha
        rw [queryOverlapEditStr_snd_eq]
        have hredir : (buildRedirectTable S.length {rankOf.getD a 0}).buildSteps ≤ 8 := by
          have := buildRedirectTable_steps_le S.length {rankOf.getD a 0}
          simp only [Finset.card_singleton] at this; omega
        have hlistP : ∀ (ps : List ℕ), (∀ p ∈ ps, p < (S.getD a []).length) →
            (ps.map fun p => (queryOverlapEditPos σ k lam S sorted trie seed
              (buildRedirectTable S.length {rankOf.getD a 0}) a p).2).sum ≤
            (ps.flatMap fun p => (editBall k (((S.getD a []).drop p).take lam)).map fun nb =>
              (queryBestOutside σ lam' sorted trie seed
                (buildRedirectTable S.length {rankOf.getD a 0}) nb.word).2).sum +
            (ps.filter fun p => decide (∃ b < S.length, b ≠ a ∧
              lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b []))).length * F := by
          intro ps; induction ps with
          | nil => intro _; simp
          | cons p ps ih =>
            intro hps
            have hp : p < (S.getD a []).length := hps p List.mem_cons_self
            have hq := (queryOverlapEditPos_spec (k := k) (by omega) hlam_pos S seed ha hp).2
            rw [hStot] at hq
            have hih := ih fun q hq' => hps q (List.mem_cons_of_mem _ hq')
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append,
              List.filter_cons]
            by_cases hl : ∃ b < S.length, b ≠ a ∧
                lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b [])
            · simp only [hl, ↓reduceIte, decide_true, List.length_cons] at hq ⊢
              dsimp only [sorted, rankOf, trie, W, lam', b, F] at hih ⊢
              exact (Nat.add_le_add hq hih).trans_eq (by ring)
            · simp only [hl, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.add_zero] at hq ⊢
              dsimp only [sorted, rankOf, trie, W, lam', b, F] at hih ⊢
              exact (Nat.add_le_add hq hih).trans_eq (by ring)
        have hlp := hlistP (List.range (S.getD a []).length) (fun _ h => List.mem_range.mp h)
        omega
      have hlistA : ∀ (as : List ℕ), (∀ a ∈ as, a < S.length) →
          (as.map fun a => (queryOverlapEditStr σ k lam S sorted rankOf trie seed a).2).sum ≤
          9 * as.length + (as.map fun a => (S.getD a []).length).sum +
          (as.flatMap fun a => (List.range (S.getD a []).length).flatMap fun p =>
            (editBall k (((S.getD a []).drop p).take lam)).map fun nb =>
              (queryBestOutside σ lam' sorted trie seed
                (buildRedirectTable S.length {rankOf.getD a 0}) nb.word).2).sum +
          (as.map fun a => ((List.range (S.getD a []).length).filter fun p =>
            decide (∃ b < S.length, b ≠ a ∧
              lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b []))).length).sum * F := by
        intro as; induction as with
        | nil => intro _; simp
        | cons a as ih =>
          intro has
          have ha := has a List.mem_cons_self
          have h1 := hperStr_le a ha
          have h2 := ih fun a' ha' => has a' (List.mem_cons_of_mem _ ha')
          simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons,
            List.sum_append]
          exact (Nat.add_le_add h1 h2).trans_eq (by ring)
      have hall := hlistA (List.range S.length) (fun _ h => List.mem_range.mp h)
      have hsum_len : ((List.range S.length).map fun a => (S.getD a []).length).sum = n := by
        have h1 : ((List.range S.length).map fun a => (S.getD a []).length) =
            (List.range S.length).map fun a => (S.map List.length).getD a 0 := by
          refine List.map_congr_left fun a ha => ?_
          have ha_lt : a < S.length := List.mem_range.mp ha
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
            List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_map]; exact ha_lt)]
          simp
        rw [h1, ← hStot]
        simpa using list_sum_range_getD (S.map List.length)
      have hlong_le := card_long_overlap_pos_edit_le (k := k) (lam := lam) hsum w
      have hsteps_eq : (solveOverlapsEdit σ k lam S seed).steps =
          radixSortSteps (max S.length 2) (radixPasses S.length W) S.length +
            (2 * S.length + 1) + trie.buildSteps +
          ((List.range S.length).map fun a =>
            (queryOverlapEditStr σ k lam S sorted rankOf trie seed a).2).sum :=
        solveOverlapsEdit_steps_eq σ k lam S seed
      have hqeq : (((List.range S.length).flatMap fun a =>
          (List.range (S.getD a []).length).flatMap fun p =>
            (editBall k (((S.getD a []).drop p).take lam)).map fun nb =>
              (queryBestOutside σ lam' sorted trie seed
                (buildRedirectTable S.length {rankOf.getD a 0}) nb.word).2).sum : ℝ) =
          ((qlist w).map (qcost w seed)).sum := by
        have hmap : (qlist w).map (qcost w seed) =
            ((List.range S.length).flatMap fun a =>
              (List.range (S.getD a []).length).flatMap fun p =>
                (editBall k (((S.getD a []).drop p).take lam)).map fun nb =>
                  (queryBestOutside σ lam' sorted trie seed
                    (buildRedirectTable S.length {rankOf.getD a 0}) nb.word).2).map
              (fun t : ℕ => (t : ℝ)) := by
          simp [qlist, qcost, S, sorted, rankOf, trie, List.map_flatMap, List.map_map,
            Function.comp_def]
        rw [hmap, ← Nat.cast_list_sum]
      have hF_le : (F : ℝ) ≤ 7 * (n : ℝ) ^ 4 := by
        have hlv : (landauVishkinLceQueries k : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
          exact_mod_cast lceQueries_le_four_sq hk_le_n hn
        have hSlenR : (S.length : ℝ) ≤ n := by exact_mod_cast (by omega : S.length ≤ n)
        have h1 : (landauVishkinLceQueries k : ℝ) * ((n : ℝ) + 1) ≤
            (4 * (n : ℝ) ^ 2) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hlv (by linarith)
        have h2 : (S.length : ℝ) * ((landauVishkinLceQueries k : ℝ) * ((n : ℝ) + 1)) ≤
            (n : ℝ) * ((4 * (n : ℝ) ^ 2) * ((n : ℝ) + 1)) :=
          mul_le_mul hSlenR h1 (by positivity) (by positivity)
        have h3 : 4 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
          rw [show (n : ℝ) ^ 4 = (n : ℝ) * (n : ℝ) ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right hn4 (by positivity)
        have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
          have : (4 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn4 4
          linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
        have h5 : (n : ℝ) * ((4 * (n : ℝ) ^ 2) * ((n : ℝ) + 1)) =
            4 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 3 := by ring
        have hFR : (F : ℝ) =
            (S.length : ℝ) * ((landauVishkinLceQueries k : ℝ) * ((n : ℝ) + 1)) + 1 := by
          dsimp only [F]; push_cast; rfl
        linarith
      have hnat_tot : (solveOverlapsEdit σ k lam S seed).steps ≤
          radixSortSteps (max S.length 2) (radixPasses S.length W) S.length +
            (2 * n + 1) + (28 * n + 40 * W + 40) + (9 * n + n) +
          ((List.range S.length).flatMap fun a =>
            (List.range (S.getD a []).length).flatMap fun p =>
              (editBall k (((S.getD a []).drop p).take lam)).map fun nb =>
                (queryBestOutside σ lam' sorted trie seed
                  (buildRedirectTable S.length {rankOf.getD a 0}) nb.word).2).sum +
          longOverlapTriplesEdit lens k lam w * F := by
        rw [hsteps_eq]
        simp only [List.length_range] at hall
        have hmul_le : ((List.range S.length).map fun a =>
            ((List.range (S.getD a []).length).filter fun p =>
              decide (∃ b < S.length, b ≠ a ∧
                lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b []))).length).sum * F ≤
            longOverlapTriplesEdit lens k lam w * F := Nat.mul_le_mul_right F hlong_le
        omega
      have hR : ((solveOverlapsEdit σ k lam S seed).steps : ℝ) ≤
          (radixSortSteps (max S.length 2) (radixPasses S.length W) S.length : ℝ) +
            (2 * (n : ℝ) + 1) + (28 * (n : ℝ) + 40 * (W : ℝ) + 40) + (9 * (n : ℝ) + (n : ℝ)) +
          ((qlist w).map (qcost w seed)).sum +
          (longOverlapTriplesEdit lens k lam w : ℝ) * (F : ℝ) := by
        have h1 : ((solveOverlapsEdit σ k lam S seed).steps : ℝ) ≤
            ((radixSortSteps (max S.length 2) (radixPasses S.length W) S.length +
              (2 * n + 1) + (28 * n + 40 * W + 40) + (9 * n + n) +
            ((List.range S.length).flatMap fun a =>
              (List.range (S.getD a []).length).flatMap fun p =>
                (editBall k (((S.getD a []).drop p).take lam)).map fun nb =>
                  (queryBestOutside σ lam' sorted trie seed
                    (buildRedirectTable S.length {rankOf.getD a 0}) nb.word).2).sum +
            longOverlapTriplesEdit lens k lam w * F : ℕ) : ℝ) := by exact_mod_cast hnat_tot
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
        rw [hqeq] at h1
        exact h1
      have hfb_mul := mul_le_mul_of_nonneg_left hF_le
        (by positivity : (0 : ℝ) ≤ (longOverlapTriplesEdit lens k lam w : ℝ))
      dsimp only [Cbase, P0] at hrad_le ⊢
      linarith
    have hq_exp : jointExpect σ n W (fun w seed => ((qlist w).map (qcost w seed)).sum) ≤
        CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
          Real.logb 2 (Real.logb 2 n) := by
      have h1 := jointExpect_list_sum σ n W qlist qcost (B := CQ * Real.logb 2 (Real.logb 2 n))
        (fun w anb _ =>
          (expected_queryBestOutside_cost_le (by omega) hlam'_pos _ _ anb.2.word).trans
            (queryCost_le_const_mul_loglog hn hCW hW_le))
      refine h1.trans ?_
      have hconst : stringExpect σ n (fun w =>
            ((qlist w).length : ℝ) * (CQ * Real.logb 2 (Real.logb 2 n))) ≤
          stringExpect σ n (fun _ =>
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) := by
        refine stringExpect_mono fun w => ?_
        have hmul := mul_le_mul_of_nonneg_right (hqlist_len w)
          (show 0 ≤ CQ * Real.logb 2 (Real.logb 2 n) by positivity)
        linarith
      simpa [stringExpect_const] using hconst
    have hfb_exp : jointExpect σ n W (fun w _ =>
        (longOverlapTriplesEdit lens k lam w : ℝ) * (7 * (n : ℝ) ^ 4)) ≤ 28 * (n : ℝ) := by
      rw [jointExpect_seed_indep]
      have hcomm : (fun w : Fin n → Fin σ =>
          (longOverlapTriplesEdit lens k lam w : ℝ) * (7 * (n : ℝ) ^ 4)) =
          fun w => (7 * (n : ℝ) ^ 4) * (longOverlapTriplesEdit lens k lam w : ℝ) := by
        funext w; ring
      rw [hcomm, stringExpect_const_mul]
      have hdec := hdecay hn hsum hpos hk hk_le
      have h1 := mul_le_mul_of_nonneg_left hdec (by positivity : (0 : ℝ) ≤ 7 * (n : ℝ) ^ 4)
      have hn_pos : (0 : ℝ) < n := by positivity
      have h2 : (7 * (n : ℝ) ^ 4) * (4 / (n : ℝ) ^ 4) = 28 := by field_simp; ring
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hdom_mul : (Cbase + 28) * (n : ℝ) ≤ (Cbase + 28) * (n : ℝ) *
        ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n)) :=
      le_mul_of_one_le_right (by positivity) hdom_ge1
    calc
      jointExpect σ n W (fun w seed =>
          ((solveOverlapsEdit σ k lam (splitByLengths lens (toWord w)) seed).steps : ℝ))
          ≤ jointExpect σ n W (fun w seed =>
              (Cbase * (n : ℝ) + ((qlist w).map (qcost w seed)).sum) +
                (longOverlapTriplesEdit lens k lam w : ℝ) * (7 * (n : ℝ) ^ 4)) :=
        jointExpect_le σ n W hstep_le
      _ = Cbase * (n : ℝ) +
            jointExpect σ n W (fun w seed => ((qlist w).map (qcost w seed)).sum) +
            jointExpect σ n W (fun w _ =>
              (longOverlapTriplesEdit lens k lam w : ℝ) * (7 * (n : ℝ) ^ 4)) := by
        rw [jointExpect_add, jointExpect_add, jointExpect_const]
      _ ≤ (Cbase + 28) * (n : ℝ) +
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n) := by linarith
      _ ≤ (Cbase + 28) * (n : ℝ) * ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) +
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n) := by linarith
      _ = Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
            Real.logb 2 (Real.logb 2 n) := by dsimp only [Ct]; ring

/-- Theorem `thm:ove` under Hamming distance (`main.tex:485-487`):
for any partition of `n ≥ 4` into positive string lengths `lens` (`lens.sum = n`) and
`1 ≤ k ≤ log_2 n / log_2(log_2 n)`, `solveOverlapsHamming` deterministically computes exact
`maxOverlapHamming k S a` for every string `a < lens.length` in `O(n)` worst-case extra space and
`O(n * (c^k / k!) * log^k n * log log n)` average-case time. -/
theorem theorem_ove_hamming {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cs > (0 : ℝ), ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n k : ℕ} {lens : List ℕ}, 4 ≤ n → lens.sum = n → (∀ l ∈ lens, 1 ≤ l) → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        let lam := Nat.ceil (α * Real.logb σ n)
        let W := Nat.clog 2 (σ + 1) * lam
        (∀ (w : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))),
          let S := splitByLengths lens (toWord w)
          let r := solveOverlapsHamming σ k lam S seed
          (∃ hlen : r.overlapsArr.length = lens.length,
            ∀ a (ha : a < lens.length),
              r.overlapsArr[a]'(hlen ▸ ha) = maxOverlapHamming k S a) ∧
          (r.extraSpace : ℝ) ≤ Cs * (n : ℝ)) ∧
        jointExpect σ n W (fun w seed =>
            ((solveOverlapsHamming σ k lam (splitByLengths lens (toWord w)) seed).steps : ℝ)) ≤
          Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) *
            (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨α, hα, hdecay⟩ := expected_longOverlapTriples_edit_decay (σ := σ) hσ 2
  set b := Nat.clog 2 (σ + 1)
  have hb : 1 ≤ b := Nat.clog_pos (by norm_num) (by omega)
  set CW : ℝ := (b : ℝ) * (α + 1)
  have hCW : 1 ≤ CW := by
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have h1 : (1 : ℝ) * 1 ≤ (b : ℝ) * (α + 1) :=
      mul_le_mul hbR (by linarith) (by norm_num) (by positivity)
    dsimp only [CW]; linarith
  set P0 : ℕ := Nat.ceil CW + 1
  set CQ : ℝ := 5 * Real.logb 2 (CW + 1) + 20
  have hCQ_pos : 0 < CQ := by
    have : 0 ≤ Real.logb 2 (CW + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  set c : ℝ := 2 * (σ : ℝ) * (α + 2)
  have hc_ge1 : (1 : ℝ) ≤ c := by
    have hσR : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
    have h1 : (4 : ℝ) * 1 ≤ (2 * (σ : ℝ)) * (α + 2) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
    dsimp only [c]; linarith
  set Cbase : ℝ := 12 * (P0 : ℝ) + 62 * CW + 65
  set Cs : ℝ := 25 * CW + 45
  set Ct : ℝ := Cbase + CQ + 12
  refine ⟨c, by linarith, Ct, by positivity, Cs, by positivity, α, hα, ?_⟩
  intro n k lens hn hsum hpos hk hk_le
  dsimp only
  let lam := Nat.ceil (α * Real.logb σ n)
  let W := b * lam
  have hm_le : lens.length ≤ n := by rw [← hsum]; exact length_le_sum_of_pos hpos
  have hlogn : (2 : ℝ) ≤ Real.logb 2 n := two_le_logb_two hn
  have hloglog : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := one_le_loglog_two hn
  have hlogσ_pos : 0 < Real.logb σ n := by
    have hσ_gt1 : (1 : ℝ) < σ := by exact_mod_cast (by omega : 1 < σ)
    exact Real.logb_pos hσ_gt1 (by exact_mod_cast (by omega : 1 < n))
  have hlam_pos : 1 ≤ lam := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have h1 : α * Real.logb σ n ≤ 0 := by
      have := Nat.le_ceil (α * Real.logb σ n); simpa [lam, h0] using this
    have h2 : 0 < α * Real.logb σ n := mul_pos (by linarith) hlogσ_pos
    linarith)
  have hW_pos : 1 ≤ W := Nat.mul_pos hb hlam_pos
  have hreg := regime_factorial_domination hn hk hk_le
  have hlam_le : (lam : ℝ) ≤ (α + 1) * Real.logb 2 n := by
    have h1 := (Nat.ceil_lt_add_one (a := α * Real.logb σ n) (by positivity)).le
    have h2 : Real.logb σ n ≤ Real.logb 2 n := logb_sigma_le_logb_two hσ hn
    have h3 : α * Real.logb σ n ≤ α * Real.logb 2 n := mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hW_le : (W : ℝ) ≤ CW * Real.logb 2 n := by
    have : (W : ℝ) = (b : ℝ) * (lam : ℝ) := by simp [W]
    rw [this]; dsimp only [CW]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlam_le (by positivity)
  have hW_le_n : (W : ℝ) ≤ CW * (n : ℝ) :=
    hW_le.trans (mul_le_mul_of_nonneg_left (logb_two_le_self hn) (by linarith))
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hdom_ge1 : (1 : ℝ) ≤ (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
      Real.logb 2 (Real.logb 2 n) := by
    have hck : (1 : ℝ) ≤ c ^ k := one_le_pow₀ hc_ge1
    have h1 : (1 : ℝ) ≤ (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by
      rw [show (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k =
        c ^ k * ((Real.logb 2 n) ^ k / (k.factorial : ℝ)) by ring]
      exact one_le_mul_of_one_le_of_one_le hck hreg.2
    exact one_le_mul_of_one_le_of_one_le h1 hloglog
  have hS_lens : ∀ w : Fin n → Fin σ,
      (splitByLengths lens (toWord w)).length = lens.length ∧
      ((splitByLengths lens (toWord w)).map List.length).sum = n := by
    intro w
    refine ⟨splitByLengths_length lens (toWord w), ?_⟩
    rw [splitByLengths_map_length lens (toWord w) (by rw [length_toWord]; omega), hsum]
  constructor
  · intro w seed
    let S := splitByLengths lens (toWord w)
    have hsp := solveOverlapsHamming_spec (k := k) (by omega) hlam_pos S seed
    have hSlen : S.length = lens.length := (hS_lens w).1
    refine ⟨by simpa [hSlen] using hsp, ?_⟩
    let sorted := buildSortedPacked σ lam S
    let trie := buildYFastTrie W sorted seed
    have hsorted_sz : sorted.size = S.length := buildSortedPacked_size σ lam S
    have htrie := buildYFastTrie_buildSteps_and_space_le hW_pos sorted
      (buildSortedPacked_sorted σ lam S) seed
    have hsp_trie : trie.wordSpace ≤ 20 * n + 25 * W + 28 := by
      have := htrie.2; rw [hsorted_sz] at this; dsimp only [trie]; omega
    have hsp_rad : radixSortSpace (max S.length 2) S.length ≤ 3 * n :=
      radixSortSpace_max_le (by omega) (by omega)
    have hnat : (solveOverlapsHamming σ k lam S seed).extraSpace ≤ 22 * n + 25 * W + 40 := by
      rw [solveOverlapsHamming_extraSpace_eq]
      dsimp only [trie, sorted, W, b] at hsp_trie ⊢
      exact max_le (by omega) (by omega)
    have hR : ((solveOverlapsHamming σ k lam S seed).extraSpace : ℝ) ≤
        22 * (n : ℝ) + 25 * (W : ℝ) + 40 := by exact_mod_cast hnat
    dsimp only [Cs]; linarith
  · let qlist (w : Fin n → Fin σ) : List (ℕ × List (Fin σ)) :=
      let S := splitByLengths lens (toWord w)
      (List.range S.length).flatMap fun a =>
        (List.range (S.getD a []).length).flatMap fun p =>
          (hammingBall k (((S.getD a []).drop p).take lam)).map fun z => (a, z)
    let qcost (w : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))) (az : ℕ × List (Fin σ)) : ℝ :=
      let S := splitByLengths lens (toWord w)
      let sorted := buildSortedPacked σ lam S
      let rankOf := buildRankOf S.length sorted
      let trie := buildYFastTrie W sorted seed
      let redir := buildRedirectTable S.length {rankOf.getD az.1 0}
      ((queryBestOutside σ lam sorted trie seed redir az.2).2 : ℝ)
    have hqlist_len : ∀ w : Fin n → Fin σ,
        ((qlist w).length : ℝ) ≤ (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by
      intro w
      let S := splitByLengths lens (toWord w)
      let posList : List (ℕ × ℕ) := (List.range S.length).flatMap fun a =>
        (List.range (S.getD a []).length).map fun p => (a, p)
      have hpos_len : posList.length = n := by
        simpa [posList, S, (hS_lens w).2] using total_positions_list_length S
      have hq_len : (qlist w).length =
          (posList.map fun ap =>
            (hammingBall k (((S.getD ap.1 []).drop ap.2).take lam)).length).sum := by
        simp only [qlist, posList, List.length_flatMap, List.map_flatMap, list_sum_flatMap,
          List.map_map, Function.comp_def, List.length_map]
        rfl
      have hsum_nat : (qlist w).length * k.factorial ≤ n * (2 * σ * (lam + k)) ^ k := by
        rw [hq_len, ← hpos_len]
        refine flatMap_ball_sum_le posList _ _ fun ap _ => ?_
        have h1 := hammingBall_length_factorial_le (by omega : 1 ≤ σ) k
          (((S.getD ap.1 []).drop ap.2).take lam)
        have htk : (((S.getD ap.1 []).drop ap.2).take lam).length ≤ lam := List.length_take_le _ _
        exact h1.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) k)
      have hbase_le : (2 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))) ≤ c * Real.logb 2 n := by
        have hsum_lk : (lam : ℝ) + (k : ℝ) ≤ (α + 2) * Real.logb 2 n := by
          linarith [hlam_le, hreg.1]
        calc
          2 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))
              ≤ 2 * (σ : ℝ) * ((α + 2) * Real.logb 2 n) :=
            mul_le_mul_of_nonneg_left hsum_lk (by positivity)
          _ = c * Real.logb 2 n := by dsimp only [c]; ring
      have hsumR : ((qlist w).length : ℝ) * (k.factorial : ℝ) ≤
          (n : ℝ) * (c * Real.logb 2 n) ^ k := by
        have h1 : ((qlist w).length : ℝ) * (k.factorial : ℝ) ≤
            (n : ℝ) * (2 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))) ^ k := by exact_mod_cast hsum_nat
        exact h1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hbase_le k) (by positivity))
      rw [mul_pow] at hsumR
      calc
        ((qlist w).length : ℝ)
            ≤ (n : ℝ) * (c ^ k * (Real.logb 2 n) ^ k) / (k.factorial : ℝ) :=
          (le_div_iff₀ (by positivity)).mpr hsumR
        _ = (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by ring
    have hstep_le : ∀ (w : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))),
        ((solveOverlapsHamming σ k lam (splitByLengths lens (toWord w)) seed).steps : ℝ) ≤
          (Cbase * (n : ℝ) + ((qlist w).map (qcost w seed)).sum) +
            (longOverlapTriplesEdit lens k lam w : ℝ) * (3 * (n : ℝ) ^ 2) := by
      intro w seed
      let S := splitByLengths lens (toWord w)
      have hSlen : S.length = lens.length := (hS_lens w).1
      have hStot : (S.map List.length).sum = n := (hS_lens w).2
      let sorted := buildSortedPacked σ lam S
      let rankOf := buildRankOf S.length sorted
      let trie := buildYFastTrie W sorted seed
      have hsorted_sz : sorted.size = S.length := buildSortedPacked_size σ lam S
      have htrie := buildYFastTrie_buildSteps_and_space_le hW_pos sorted
        (buildSortedPacked_sorted σ lam S) seed
      have hrad_le := radixSortSteps_le_linear hn (by omega : S.length ≤ n) hCW hW_le
      have ht_b : trie.buildSteps ≤ 28 * n + 40 * W + 40 := by
        have := htrie.1; rw [hsorted_sz] at this; dsimp only [trie]; omega
      let F := S.length * (n + 1) + 1
      have hperStr_le : ∀ a (ha : a < S.length),
          (queryOverlapHammingStr σ k lam S sorted rankOf trie seed a).2 ≤
            9 + (S.getD a []).length +
            ((List.range (S.getD a []).length).flatMap fun p =>
              (hammingBall k (((S.getD a []).drop p).take lam)).map fun z =>
                (queryBestOutside σ lam sorted trie seed
                  (buildRedirectTable S.length {rankOf.getD a 0}) z).2).sum +
            ((List.range (S.getD a []).length).filter fun p =>
              decide (∃ b < S.length, b ≠ a ∧
                lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b []))).length * F := by
        intro a ha
        rw [queryOverlapHammingStr_snd_eq]
        have hredir : (buildRedirectTable S.length {rankOf.getD a 0}).buildSteps ≤ 8 := by
          have := buildRedirectTable_steps_le S.length {rankOf.getD a 0}
          simp only [Finset.card_singleton] at this; omega
        have hlistP : ∀ (ps : List ℕ), (∀ p ∈ ps, p < (S.getD a []).length) →
            (ps.map fun p => (queryOverlapHammingPos σ k lam S sorted trie seed
              (buildRedirectTable S.length {rankOf.getD a 0}) a p).2).sum ≤
            (ps.flatMap fun p => (hammingBall k (((S.getD a []).drop p).take lam)).map fun z =>
              (queryBestOutside σ lam sorted trie seed
                (buildRedirectTable S.length {rankOf.getD a 0}) z).2).sum +
            (ps.filter fun p => decide (∃ b < S.length, b ≠ a ∧
              lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b []))).length * F := by
          intro ps; induction ps with
          | nil => intro _; simp
          | cons p ps ih =>
            intro hps
            have hp : p < (S.getD a []).length := hps p List.mem_cons_self
            have hq := (queryOverlapHammingPos_spec (k := k) (by omega) hlam_pos S seed ha hp).2
            rw [hStot] at hq
            have hih := ih fun q hq' => hps q (List.mem_cons_of_mem _ hq')
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append,
              List.filter_cons]
            by_cases hlE : ∃ b < S.length, b ≠ a ∧
                lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b [])
            · have hq' : (queryOverlapHammingPos σ k lam S sorted trie seed
                  (buildRedirectTable S.length {rankOf.getD a 0}) a p).2 ≤
                  ((hammingBall k (((S.getD a []).drop p).take lam)).map fun z =>
                    (queryBestOutside σ lam sorted trie seed
                      (buildRedirectTable S.length {rankOf.getD a 0}) z).2).sum + F := by
                refine hq.trans ?_
                dsimp only [sorted, rankOf, trie, W, b, F]
                split_ifs <;> omega
              simp only [hlE, decide_true, ↓reduceIte, List.length_cons]
              dsimp only [sorted, rankOf, trie, W, b, F] at hq' hih ⊢
              exact (Nat.add_le_add hq' hih).trans_eq (by ring)
            · have hnoH : ¬ ∃ b < S.length, b ≠ a ∧
                  lam ≤ lcpHamming k ((S.getD a []).drop p) (S.getD b []) := by
                rintro ⟨b, hb_lt, hb_ne, hh⟩
                exact hlE ⟨b, hb_lt, hb_ne, hh.trans (lcpHamming_le_lcpEdit k _ _)⟩
              simp only [hnoH, ↓reduceIte, Nat.add_zero] at hq
              simp only [hlE, decide_false, Bool.false_eq_true, ↓reduceIte]
              dsimp only [sorted, rankOf, trie, W, b, F] at hq hih ⊢
              exact (Nat.add_le_add hq hih).trans_eq (by ring)
        have hlp := hlistP (List.range (S.getD a []).length) (fun _ h => List.mem_range.mp h)
        omega
      have hlistA : ∀ (as : List ℕ), (∀ a ∈ as, a < S.length) →
          (as.map fun a => (queryOverlapHammingStr σ k lam S sorted rankOf trie seed a).2).sum ≤
          9 * as.length + (as.map fun a => (S.getD a []).length).sum +
          (as.flatMap fun a => (List.range (S.getD a []).length).flatMap fun p =>
            (hammingBall k (((S.getD a []).drop p).take lam)).map fun z =>
              (queryBestOutside σ lam sorted trie seed
                (buildRedirectTable S.length {rankOf.getD a 0}) z).2).sum +
          (as.map fun a => ((List.range (S.getD a []).length).filter fun p =>
            decide (∃ b < S.length, b ≠ a ∧
              lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b []))).length).sum * F := by
        intro as; induction as with
        | nil => intro _; simp
        | cons a as ih =>
          intro has
          have ha := has a List.mem_cons_self
          have h1 := hperStr_le a ha
          have h2 := ih fun a' ha' => has a' (List.mem_cons_of_mem _ ha')
          simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons,
            List.sum_append]
          exact (Nat.add_le_add h1 h2).trans_eq (by ring)
      have hall := hlistA (List.range S.length) (fun _ h => List.mem_range.mp h)
      have hsum_len : ((List.range S.length).map fun a => (S.getD a []).length).sum = n := by
        have h1 : ((List.range S.length).map fun a => (S.getD a []).length) =
            (List.range S.length).map fun a => (S.map List.length).getD a 0 := by
          refine List.map_congr_left fun a ha => ?_
          have ha_lt : a < S.length := List.mem_range.mp ha
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
            List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_map]; exact ha_lt)]
          simp
        rw [h1, ← hStot]
        simpa using list_sum_range_getD (S.map List.length)
      have hlong_le := card_long_overlap_pos_edit_le (k := k) (lam := lam) hsum w
      have hsteps_eq : (solveOverlapsHamming σ k lam S seed).steps =
          radixSortSteps (max S.length 2) (radixPasses S.length W) S.length +
            (2 * S.length + 1) + trie.buildSteps +
          ((List.range S.length).map fun a =>
            (queryOverlapHammingStr σ k lam S sorted rankOf trie seed a).2).sum :=
        solveOverlapsHamming_steps_eq σ k lam S seed
      have hqeq : (((List.range S.length).flatMap fun a =>
          (List.range (S.getD a []).length).flatMap fun p =>
            (hammingBall k (((S.getD a []).drop p).take lam)).map fun z =>
              (queryBestOutside σ lam sorted trie seed
                (buildRedirectTable S.length {rankOf.getD a 0}) z).2).sum : ℝ) =
          ((qlist w).map (qcost w seed)).sum := by
        have hmap : (qlist w).map (qcost w seed) =
            ((List.range S.length).flatMap fun a =>
              (List.range (S.getD a []).length).flatMap fun p =>
                (hammingBall k (((S.getD a []).drop p).take lam)).map fun z =>
                  (queryBestOutside σ lam sorted trie seed
                    (buildRedirectTable S.length {rankOf.getD a 0}) z).2).map
              (fun t : ℕ => (t : ℝ)) := by
          simp [qlist, qcost, S, sorted, rankOf, trie, List.map_flatMap, List.map_map,
            Function.comp_def]
        rw [hmap, ← Nat.cast_list_sum]
      have hF_le : (F : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by
        have hSlenR : (S.length : ℝ) ≤ n := by exact_mod_cast (by omega : S.length ≤ n)
        have h1 : (S.length : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hSlenR (by linarith)
        have h2 : (n : ℝ) * ((n : ℝ) + 1) = (n : ℝ) ^ 2 + (n : ℝ) := by ring
        have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
        have hFR : (F : ℝ) = (S.length : ℝ) * ((n : ℝ) + 1) + 1 := by
          dsimp only [F]; push_cast; rfl
        linarith
      have hnat_tot : (solveOverlapsHamming σ k lam S seed).steps ≤
          radixSortSteps (max S.length 2) (radixPasses S.length W) S.length +
            (2 * n + 1) + (28 * n + 40 * W + 40) + (9 * n + n) +
          ((List.range S.length).flatMap fun a =>
            (List.range (S.getD a []).length).flatMap fun p =>
              (hammingBall k (((S.getD a []).drop p).take lam)).map fun z =>
                (queryBestOutside σ lam sorted trie seed
                  (buildRedirectTable S.length {rankOf.getD a 0}) z).2).sum +
          longOverlapTriplesEdit lens k lam w * F := by
        rw [hsteps_eq]
        simp only [List.length_range] at hall
        have hmul_le : ((List.range S.length).map fun a =>
            ((List.range (S.getD a []).length).filter fun p =>
              decide (∃ b < S.length, b ≠ a ∧
                lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b []))).length).sum * F ≤
            longOverlapTriplesEdit lens k lam w * F := Nat.mul_le_mul_right F hlong_le
        omega
      have hR : ((solveOverlapsHamming σ k lam S seed).steps : ℝ) ≤
          (radixSortSteps (max S.length 2) (radixPasses S.length W) S.length : ℝ) +
            (2 * (n : ℝ) + 1) + (28 * (n : ℝ) + 40 * (W : ℝ) + 40) + (9 * (n : ℝ) + (n : ℝ)) +
          ((qlist w).map (qcost w seed)).sum +
          (longOverlapTriplesEdit lens k lam w : ℝ) * (F : ℝ) := by
        have h1 : ((solveOverlapsHamming σ k lam S seed).steps : ℝ) ≤
            ((radixSortSteps (max S.length 2) (radixPasses S.length W) S.length +
              (2 * n + 1) + (28 * n + 40 * W + 40) + (9 * n + n) +
            ((List.range S.length).flatMap fun a =>
              (List.range (S.getD a []).length).flatMap fun p =>
                (hammingBall k (((S.getD a []).drop p).take lam)).map fun z =>
                  (queryBestOutside σ lam sorted trie seed
                    (buildRedirectTable S.length {rankOf.getD a 0}) z).2).sum +
            longOverlapTriplesEdit lens k lam w * F : ℕ) : ℝ) := by exact_mod_cast hnat_tot
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
        rw [hqeq] at h1
        exact h1
      have hfb_mul := mul_le_mul_of_nonneg_left hF_le
        (by positivity : (0 : ℝ) ≤ (longOverlapTriplesEdit lens k lam w : ℝ))
      dsimp only [Cbase, P0] at hrad_le ⊢
      linarith
    have hq_exp : jointExpect σ n W (fun w seed => ((qlist w).map (qcost w seed)).sum) ≤
        CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
          Real.logb 2 (Real.logb 2 n) := by
      have h1 := jointExpect_list_sum σ n W qlist qcost (B := CQ * Real.logb 2 (Real.logb 2 n))
        (fun w az _ =>
          (expected_queryBestOutside_cost_le (by omega) hlam_pos _ _ az.2).trans
            (queryCost_le_const_mul_loglog hn hCW hW_le))
      refine h1.trans ?_
      have hconst : stringExpect σ n (fun w =>
            ((qlist w).length : ℝ) * (CQ * Real.logb 2 (Real.logb 2 n))) ≤
          stringExpect σ n (fun _ =>
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) := by
        refine stringExpect_mono fun w => ?_
        have hmul := mul_le_mul_of_nonneg_right (hqlist_len w)
          (show 0 ≤ CQ * Real.logb 2 (Real.logb 2 n) by positivity)
        linarith
      simpa [stringExpect_const] using hconst
    have hfb_exp : jointExpect σ n W (fun w _ =>
        (longOverlapTriplesEdit lens k lam w : ℝ) * (3 * (n : ℝ) ^ 2)) ≤ 12 * (n : ℝ) := by
      rw [jointExpect_seed_indep]
      have hcomm : (fun w : Fin n → Fin σ =>
          (longOverlapTriplesEdit lens k lam w : ℝ) * (3 * (n : ℝ) ^ 2)) =
          fun w => (3 * (n : ℝ) ^ 2) * (longOverlapTriplesEdit lens k lam w : ℝ) := by
        funext w; ring
      rw [hcomm, stringExpect_const_mul]
      have hdec := hdecay hn hsum hpos hk hk_le
      have h1 := mul_le_mul_of_nonneg_left hdec (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) ^ 2)
      have hn_pos : (0 : ℝ) < n := by positivity
      have h2 : (3 * (n : ℝ) ^ 2) * (4 / (n : ℝ) ^ 2) = 12 := by field_simp; ring
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hdom_mul : (Cbase + 12) * (n : ℝ) ≤ (Cbase + 12) * (n : ℝ) *
        ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n)) :=
      le_mul_of_one_le_right (by positivity) hdom_ge1
    calc
      jointExpect σ n W (fun w seed =>
          ((solveOverlapsHamming σ k lam (splitByLengths lens (toWord w)) seed).steps : ℝ))
          ≤ jointExpect σ n W (fun w seed =>
              (Cbase * (n : ℝ) + ((qlist w).map (qcost w seed)).sum) +
                (longOverlapTriplesEdit lens k lam w : ℝ) * (3 * (n : ℝ) ^ 2)) :=
        jointExpect_le σ n W hstep_le
      _ = Cbase * (n : ℝ) +
            jointExpect σ n W (fun w seed => ((qlist w).map (qcost w seed)).sum) +
            jointExpect σ n W (fun w _ =>
              (longOverlapTriplesEdit lens k lam w : ℝ) * (3 * (n : ℝ) ^ 2)) := by
        rw [jointExpect_add, jointExpect_add, jointExpect_const]
      _ ≤ (Cbase + 12) * (n : ℝ) +
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n) := by linarith
      _ ≤ (Cbase + 12) * (n : ℝ) * ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) +
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n) := by linarith
      _ = Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
            Real.logb 2 (Real.logb 2 n) := by dsimp only [Ct]; ring

end OverlapsMainTheorems

end Papers.arxiv_1801_04425
