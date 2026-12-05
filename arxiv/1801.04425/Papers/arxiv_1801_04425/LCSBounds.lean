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

public import Papers.arxiv_1801_04425.LCSAlgorithm

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 5: Average-Case Complexity Bounds for `thm:lcs`

This module completes the proof of Theorem `thm:lcs` (`main.tex:471-473`) and its Remark
(`main.tex:475-477`) under both Levenshtein edit distance (`theorem_lcs_edit`) and Hamming
distance (`theorem_lcs_hamming`), showing `O(n * (c^k / k!) * log^k n * log log n)` average-case
time and `O(n)` worst-case extra space.
-/

public section

namespace Papers.arxiv_1801_04425

section LCSMainTheorems

/-- Theorem `thm:lcs` under Levenshtein edit distance (`main.tex:471-477`):
given two independent uniform random strings `x` and `y` of lengths `nx, ny ≤ n` (`4 ≤ n`) and
`1 ≤ k ≤ log_2 n / log_2(log_2 n)`, `solveLcsEdit` deterministically computes exact `Λ_{x,y}`,
`Λ_{y,x}`, `Dist_k(x, y)`, and `LCS_k(x, y)` for every `(x, y, seed)` in `O(n)` worst-case extra
space and `O(n * (c^k / k!) * log^k n * log log n)` average-case time. -/
theorem theorem_lcs_edit {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cs > (0 : ℝ), ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n nx ny k : ℕ}, 4 ≤ n → nx ≤ n → ny ≤ n → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        let lam := Nat.ceil (α * Real.logb σ n)
        let W := Nat.clog 2 (σ + 1) * (lam + k)
        (∀ (xy : Fin (nx + ny) → Fin σ) (seed : Fin (2 ^ (W - 1))),
          let x := (toWord xy).take nx
          let y := (toWord xy).drop nx
          let r := solveLcsEdit σ k lam x y seed
          (∃ h1 : r.lamXY.length = nx,
            ∀ i (hi : i < nx), r.lamXY[i]'(h1 ▸ hi) = lambdaEdit k x y i) ∧
          (∃ h2 : r.lamYX.length = ny,
            ∀ j (hj : j < ny), r.lamYX[j]'(h2 ▸ hj) = lambdaEdit k y x j) ∧
          r.dist = acsDist (lambdaEdit k x y) (lambdaEdit k y x)
            (lambdaEdit k x x) (lambdaEdit k y y) nx ny ∧
          r.lcs = lcsWithErrors (lambdaEdit k x y) nx ∧
          (r.extraSpace : ℝ) ≤ Cs * (n : ℝ)) ∧
        jointExpect σ (nx + ny) W (fun xy seed =>
            ((solveLcsEdit σ k lam ((toWord xy).take nx) ((toWord xy).drop nx) seed).steps : ℝ)) ≤
          Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) *
            (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨α, hα, hdecay⟩ := expected_longIndepPairs_edit_both_decay (σ := σ) hσ 4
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
  have hc_ge1 : (1 : ℝ) ≤ c := by
    have hσR : (2 : ℝ) ≤ σ := by exact_mod_cast hσ
    nlinarith
  set Cdir : ℝ := 12 * (P0 : ℝ) + 62 * CW + 55
  set Cs : ℝ := 25 * CW + 46
  set Ct : ℝ := 2 * Cdir + 2 * CQ + 66
  refine ⟨c, by linarith, Ct, by positivity, Cs, by positivity, α, hα, ?_⟩
  intro n nx ny k hn hnx hny hk hk_le
  dsimp only
  let lam := Nat.ceil (α * Real.logb σ n)
  let lam' := lam + k
  let W := b * lam'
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
  have hk_le_n : k ≤ n := by exact_mod_cast (hreg.1.trans (logb_two_le_self hn))
  have hdom_ge1 : (1 : ℝ) ≤ (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
      Real.logb 2 (Real.logb 2 n) := by
    have hck : (1 : ℝ) ≤ c ^ k := one_le_pow₀ hc_ge1
    have h1 : (1 : ℝ) ≤ (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by
      have : (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k =
          c ^ k * ((Real.logb 2 n) ^ k / (k.factorial : ℝ)) := by ring
      rw [this]
      exact one_le_mul_of_one_le_of_one_le hck hreg.2
    exact one_le_mul_of_one_le_of_one_le h1 hloglog
  have hlen_xy : ∀ xy : Fin (nx + ny) → Fin σ,
      ((toWord xy).take nx).length = nx ∧ ((toWord xy).drop nx).length = ny := fun xy =>
    ⟨by simp [length_toWord], by simp [length_toWord]⟩
  constructor
  · intro xy seed
    have ⟨hlx, hly⟩ := hlen_xy xy
    have hsp := solveLcsEdit_spec (k := k) (by omega) hlam_pos
      ((toWord xy).take nx) ((toWord xy).drop nx) seed
    have hb1 := solveLambdaEdit_dir_bounds hσ hn hlam_pos hCW hk_le_n hW_le
      ((toWord xy).take nx) ((toWord xy).drop nx) (by omega) (by omega) seed
    have hb2 := solveLambdaEdit_dir_bounds hσ hn hlam_pos hCW hk_le_n hW_le
      ((toWord xy).drop nx) ((toWord xy).take nx) (by omega) (by omega) seed
    refine ⟨by simpa [hlx] using hsp.1, by simpa [hly] using hsp.2.1,
      by simpa [hlx, hly] using hsp.2.2.1, by simpa [hlx] using hsp.2.2.2, ?_⟩
    have hsp_eq : ((solveLcsEdit σ k lam ((toWord xy).take nx)
          ((toWord xy).drop nx) seed).extraSpace : ℝ) =
        max ((solveLambdaEdit σ k lam ((toWord xy).take nx)
              ((toWord xy).drop nx) seed).extraSpace : ℝ)
            ((solveLambdaEdit σ k lam ((toWord xy).drop nx)
              ((toWord xy).take nx) seed).extraSpace : ℝ) + 4 := by
      rw [solveLcsEdit_extraSpace_eq]; push_cast; rfl
    rw [hsp_eq]
    have hmax : max _ _ ≤ (25 * CW + 45) * (n : ℝ) := max_le hb1.1 hb2.1
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [Cs]; linarith
  · let qlistXY (xy : Fin (nx + ny) → Fin σ) : List (EditNeighbor σ) :=
      (List.range nx).flatMap fun i => editBall k ((((toWord xy).take nx).drop i).take lam)
    let qlistYX (xy : Fin (nx + ny) → Fin σ) : List (EditNeighbor σ) :=
      (List.range ny).flatMap fun j => editBall k ((((toWord xy).drop nx).drop j).take lam)
    let qcostXY (xy : Fin (nx + ny) → Fin σ) (seed : Fin (2 ^ (W - 1))) (nb : EditNeighbor σ) : ℝ :=
      let y := (toWord xy).drop nx
      let wordsY := (List.range ny).map fun j => y.drop j
      let sorted := buildSortedPacked σ lam' wordsY
      let trie := buildYFastTrie W sorted seed
      ((queryBestOutside σ lam' sorted trie seed (buildRedirectTable ny ∅) nb.word).2 : ℝ)
    let qcostYX (xy : Fin (nx + ny) → Fin σ) (seed : Fin (2 ^ (W - 1))) (nb : EditNeighbor σ) : ℝ :=
      let x := (toWord xy).take nx
      let wordsX := (List.range nx).map fun i => x.drop i
      let sorted := buildSortedPacked σ lam' wordsX
      let trie := buildYFastTrie W sorted seed
      ((queryBestOutside σ lam' sorted trie seed (buildRedirectTable nx ∅) nb.word).2 : ℝ)
    have hball_sum_le : ∀ (w : List (Fin σ)), w.length ≤ n →
        ((((List.range w.length).flatMap fun i =>
            editBall k ((w.drop i).take lam)).length : ℕ) : ℝ) ≤
          (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by
      intro w hw
      have hlen_each : ∀ i ∈ List.range w.length,
          (editBall k ((w.drop i).take lam)).length * k.factorial ≤ (3 * σ * (lam + k)) ^ k := by
        intro i _
        have h1 := editBall_length_factorial_le (by omega : 1 ≤ σ) k ((w.drop i).take lam)
        have htk : ((w.drop i).take lam).length ≤ lam := List.length_take_le _ _
        exact h1.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) k)
      have hsum_nat : ((List.range w.length).flatMap fun i =>
          editBall k ((w.drop i).take lam)).length * k.factorial ≤ n * (3 * σ * (lam + k)) ^ k := by
        rw [List.length_flatMap]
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
        have h1 := hmul (List.range w.length) (fun i => (editBall k ((w.drop i).take lam)).length)
          ((3 * σ * (lam + k)) ^ k) hlen_each
        simp only [List.length_range] at h1
        exact h1.trans (Nat.mul_le_mul_right _ hw)
      have hbase_le : (3 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))) ≤ c * Real.logb 2 n := by
        have hsum_lk : (lam : ℝ) + (k : ℝ) ≤ (α + 2) * Real.logb 2 n := by
          linarith [hlam_le, hreg.1]
        calc
          3 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))
              ≤ 3 * (σ : ℝ) * ((α + 2) * Real.logb 2 n) :=
            mul_le_mul_of_nonneg_left hsum_lk (by positivity)
          _ = c * Real.logb 2 n := by dsimp only [c]; ring
      have hsumR : (((List.range w.length).flatMap fun i =>
            editBall k ((w.drop i).take lam)).length : ℝ) * (k.factorial : ℝ) ≤
          (n : ℝ) * (c * Real.logb 2 n) ^ k := by
        have h1 : (((List.range w.length).flatMap fun i =>
              editBall k ((w.drop i).take lam)).length : ℝ) * (k.factorial : ℝ) ≤
            (n : ℝ) * (3 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))) ^ k := by exact_mod_cast hsum_nat
        exact h1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hbase_le k) (by positivity))
      rw [mul_pow] at hsumR
      calc
        (((List.range w.length).flatMap fun i => editBall k ((w.drop i).take lam)).length : ℝ)
            ≤ (n : ℝ) * (c ^ k * (Real.logb 2 n) ^ k) / (k.factorial : ℝ) :=
          (le_div_iff₀ (by positivity)).mpr hsumR
        _ = (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by ring
    have hstep_le : ∀ (xy : Fin (nx + ny) → Fin σ) (seed : Fin (2 ^ (W - 1))),
        ((solveLcsEdit σ k lam ((toWord xy).take nx) ((toWord xy).drop nx) seed).steps : ℝ) ≤
          ((2 * Cdir + 10) * (n : ℝ) + ((qlistXY xy).map (qcostXY xy seed)).sum) +
          (((qlistYX xy).map (qcostYX xy seed)).sum +
            ((longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) * (7 * (n : ℝ) ^ 4) +
              (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) * (7 * (n : ℝ) ^ 4))) := by
      intro xy seed
      have ⟨hlx, hly⟩ := hlen_xy xy
      have hb1 := (solveLambdaEdit_dir_bounds hσ hn hlam_pos hCW hk_le_n hW_le
        ((toWord xy).take nx) ((toWord xy).drop nx) (by omega) (by omega) seed).2
      have hb2 := (solveLambdaEdit_dir_bounds hσ hn hlam_pos hCW hk_le_n hW_le
        ((toWord xy).drop nx) ((toWord xy).take nx) (by omega) (by omega) seed).2
      have hcard := card_long_lambdaEdit_le (k := k) hlam_pos xy
      have hc1 : (((Finset.range ((toWord xy).take nx).length).filter
          fun i => lam ≤ lambdaEdit k ((toWord xy).take nx) ((toWord xy).drop nx) i).card : ℝ) ≤
          (longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) := by
        rw [hlx]; exact_mod_cast hcard.1
      have hc2 : (((Finset.range ((toWord xy).drop nx).length).filter
          fun j => lam ≤ lambdaEdit k ((toWord xy).drop nx) ((toWord xy).take nx) j).card : ℝ) ≤
          (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) := by
        rw [hly]; exact_mod_cast hcard.2
      have hq1 : (((List.range ((toWord xy).take nx).length).flatMap fun i =>
          (editBall k ((((toWord xy).take nx).drop i).take lam)).map fun nb =>
            (queryBestOutside σ lam'
              (buildSortedPacked σ lam' ((List.range ((toWord xy).drop nx).length).map
                fun j => ((toWord xy).drop nx).drop j))
              (buildYFastTrie W
                (buildSortedPacked σ lam' ((List.range ((toWord xy).drop nx).length).map
                  fun j => ((toWord xy).drop nx).drop j)) seed)
              seed (buildRedirectTable ((toWord xy).drop nx).length ∅) nb.word).2).sum : ℝ) =
          ((qlistXY xy).map (qcostXY xy seed)).sum := by
        rw [hlx, hly]
        have hmap : (qlistXY xy).map (qcostXY xy seed) =
            ((List.range nx).flatMap fun i =>
              (editBall k ((((toWord xy).take nx).drop i).take lam)).map fun nb =>
                (queryBestOutside σ lam'
                  (buildSortedPacked σ lam' ((List.range ny).map
                    fun j => ((toWord xy).drop nx).drop j))
                  (buildYFastTrie W
                    (buildSortedPacked σ lam' ((List.range ny).map
                      fun j => ((toWord xy).drop nx).drop j)) seed)
                  seed (buildRedirectTable ny ∅) nb.word).2).map (fun t : ℕ => (t : ℝ)) := by
          simp [qlistXY, qcostXY, List.map_flatMap, List.map_map, Function.comp_def]
        rw [hmap, ← Nat.cast_list_sum]
      have hq2 : (((List.range ((toWord xy).drop nx).length).flatMap fun j =>
          (editBall k ((((toWord xy).drop nx).drop j).take lam)).map fun nb =>
            (queryBestOutside σ lam'
              (buildSortedPacked σ lam' ((List.range ((toWord xy).take nx).length).map
                fun i => ((toWord xy).take nx).drop i))
              (buildYFastTrie W
                (buildSortedPacked σ lam' ((List.range ((toWord xy).take nx).length).map
                  fun i => ((toWord xy).take nx).drop i)) seed)
              seed (buildRedirectTable ((toWord xy).take nx).length ∅) nb.word).2).sum : ℝ) =
          ((qlistYX xy).map (qcostYX xy seed)).sum := by
        rw [hlx, hly]
        have hmap : (qlistYX xy).map (qcostYX xy seed) =
            ((List.range ny).flatMap fun j =>
              (editBall k ((((toWord xy).drop nx).drop j).take lam)).map fun nb =>
                (queryBestOutside σ lam'
                  (buildSortedPacked σ lam' ((List.range nx).map
                    fun i => ((toWord xy).take nx).drop i))
                  (buildYFastTrie W
                    (buildSortedPacked σ lam' ((List.range nx).map
                      fun i => ((toWord xy).take nx).drop i)) seed)
                  seed (buildRedirectTable nx ∅) nb.word).2).map (fun t : ℕ => (t : ℝ)) := by
          simp [qlistYX, qcostYX, List.map_flatMap, List.map_map, Function.comp_def]
        rw [hmap, ← Nat.cast_list_sum]
      have hst_eq : ((solveLcsEdit σ k lam ((toWord xy).take nx) ((toWord xy).drop nx) seed).steps :
          ℝ) =
          ((solveLambdaEdit σ k lam ((toWord xy).take nx) ((toWord xy).drop nx) seed).steps : ℝ) +
          ((solveLambdaEdit σ k lam ((toWord xy).drop nx) ((toWord xy).take nx) seed).steps : ℝ) +
          (3 * ((nx : ℝ) + (ny : ℝ)) + 10) := by
        rw [solveLcsEdit_steps_eq, hlx, hly]; push_cast; rfl
      rw [hst_eq]
      rw [hq1] at hb1; rw [hq2] at hb2
      have h7nn : (0 : ℝ) ≤ 7 * (n : ℝ) ^ 4 := by positivity
      have hfb1 := mul_le_mul_of_nonneg_right hc1 h7nn
      have hfb2 := mul_le_mul_of_nonneg_right hc2 h7nn
      have hnxR : (nx : ℝ) ≤ n := by exact_mod_cast hnx
      have hnyR : (ny : ℝ) ≤ n := by exact_mod_cast hny
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      dsimp only [Cdir, P0] at hb1 hb2 ⊢
      linarith
    have hqXY_exp : jointExpect σ (nx + ny) W
        (fun xy seed => ((qlistXY xy).map (qcostXY xy seed)).sum) ≤
        CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
          Real.logb 2 (Real.logb 2 n) := by
      have h1 := jointExpect_list_sum σ (nx + ny) W qlistXY qcostXY
        (B := CQ * Real.logb 2 (Real.logb 2 n))
        (fun xy nb _ =>
          (expected_queryBestOutside_cost_le (by omega) hlam'_pos _ _ nb.word).trans
            (queryCost_le_const_mul_loglog hn hCW hW_le))
      refine h1.trans ?_
      have hconst : stringExpect σ (nx + ny) (fun xy =>
            ((qlistXY xy).length : ℝ) * (CQ * Real.logb 2 (Real.logb 2 n))) ≤
          stringExpect σ (nx + ny) (fun _ =>
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) := by
        refine stringExpect_mono fun xy => ?_
        have hl := hball_sum_le ((toWord xy).take nx) (by rw [(hlen_xy xy).1]; exact hnx)
        rw [(hlen_xy xy).1] at hl
        have hmul := mul_le_mul_of_nonneg_right hl (show 0 ≤ CQ * Real.logb 2 (Real.logb 2 n) by
          positivity)
        linarith
      simpa [stringExpect_const] using hconst
    have hqYX_exp : jointExpect σ (nx + ny) W
        (fun xy seed => ((qlistYX xy).map (qcostYX xy seed)).sum) ≤
        CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
          Real.logb 2 (Real.logb 2 n) := by
      have h1 := jointExpect_list_sum σ (nx + ny) W qlistYX qcostYX
        (B := CQ * Real.logb 2 (Real.logb 2 n))
        (fun xy nb _ =>
          (expected_queryBestOutside_cost_le (by omega) hlam'_pos _ _ nb.word).trans
            (queryCost_le_const_mul_loglog hn hCW hW_le))
      refine h1.trans ?_
      have hconst : stringExpect σ (nx + ny) (fun xy =>
            ((qlistYX xy).length : ℝ) * (CQ * Real.logb 2 (Real.logb 2 n))) ≤
          stringExpect σ (nx + ny) (fun _ =>
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) := by
        refine stringExpect_mono fun xy => ?_
        have hl := hball_sum_le ((toWord xy).drop nx) (by rw [(hlen_xy xy).2]; exact hny)
        rw [(hlen_xy xy).2] at hl
        have hmul := mul_le_mul_of_nonneg_right hl (show 0 ≤ CQ * Real.logb 2 (Real.logb 2 n) by
          positivity)
        linarith
      simpa [stringExpect_const] using hconst
    obtain ⟨hdec1, hdec2⟩ := hdecay hn hnx hny hk hk_le
    have hfb1_exp : jointExpect σ (nx + ny) W (fun xy _ =>
        (longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) * (7 * (n : ℝ) ^ 4)) ≤
        28 * (n : ℝ) := by
      rw [jointExpect_seed_indep]
      have hcomm : (fun xy : Fin (nx + ny) → Fin σ =>
          (longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) * (7 * (n : ℝ) ^ 4)) =
          fun xy => (7 * (n : ℝ) ^ 4) *
            (longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) := by
        funext xy; ring
      rw [hcomm, stringExpect_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hdec1 (by positivity : (0 : ℝ) ≤ 7 * (n : ℝ) ^ 4)
      have hn_pos : (0 : ℝ) < n := by positivity
      have h2 : (7 * (n : ℝ) ^ 4) * (4 / (n : ℝ) ^ 4) = 28 := by field_simp; ring
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hfb2_exp : jointExpect σ (nx + ny) W (fun xy _ =>
        (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) * (7 * (n : ℝ) ^ 4)) ≤
        28 * (n : ℝ) := by
      rw [jointExpect_seed_indep]
      have hcomm : (fun xy : Fin (nx + ny) → Fin σ =>
          (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) * (7 * (n : ℝ) ^ 4)) =
          fun xy => (7 * (n : ℝ) ^ 4) *
            (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) := by
        funext xy; ring
      rw [hcomm, stringExpect_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hdec2 (by positivity : (0 : ℝ) ≤ 7 * (n : ℝ) ^ 4)
      have hn_pos : (0 : ℝ) < n := by positivity
      have h2 : (7 * (n : ℝ) ^ 4) * (4 / (n : ℝ) ^ 4) = 28 := by field_simp; ring
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hdom_mul : (2 * Cdir + 66) * (n : ℝ) ≤ (2 * Cdir + 66) * (n : ℝ) *
        ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n)) :=
      le_mul_of_one_le_right (by positivity) hdom_ge1
    calc
      jointExpect σ (nx + ny) W (fun xy seed =>
          ((solveLcsEdit σ k lam ((toWord xy).take nx) ((toWord xy).drop nx) seed).steps : ℝ))
          ≤ jointExpect σ (nx + ny) W (fun xy seed =>
              ((2 * Cdir + 10) * (n : ℝ) + ((qlistXY xy).map (qcostXY xy seed)).sum) +
              (((qlistYX xy).map (qcostYX xy seed)).sum +
                ((longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) * (7 * (n : ℝ) ^ 4) +
                  (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) *
                    (7 * (n : ℝ) ^ 4)))) :=
        jointExpect_le σ (nx + ny) W hstep_le
      _ = (2 * Cdir + 10) * (n : ℝ) +
            jointExpect σ (nx + ny) W (fun xy seed => ((qlistXY xy).map (qcostXY xy seed)).sum) +
            jointExpect σ (nx + ny) W (fun xy seed => ((qlistYX xy).map (qcostYX xy seed)).sum) +
            jointExpect σ (nx + ny) W (fun xy _ =>
              (longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) * (7 * (n : ℝ) ^ 4)) +
            jointExpect σ (nx + ny) W (fun xy _ =>
              (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) * (7 * (n : ℝ) ^ 4)) := by
        rw [jointExpect_add, jointExpect_add, jointExpect_add, jointExpect_add, jointExpect_const]
        ring
      _ ≤ (2 * Cdir + 66) * (n : ℝ) +
            2 * CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n) := by linarith
      _ ≤ (2 * Cdir + 66) * (n : ℝ) * ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) +
            2 * CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n) := by linarith
      _ = Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
            Real.logb 2 (Real.logb 2 n) := by dsimp only [Ct]; ring

/-- Theorem `thm:lcs` under Hamming distance (`main.tex:471-477`):
given two independent uniform random strings `x` and `y` of lengths `nx, ny ≤ n` (`4 ≤ n`) and
`1 ≤ k ≤ log_2 n / log_2(log_2 n)`, `solveLcsHamming` deterministically computes exact `Λ_{x,y}`,
`Λ_{y,x}`, `Dist_k(x, y)`, and `LCS_k(x, y)` for every `(x, y, seed)` in `O(n)` worst-case extra
space and `O(n * (c^k / k!) * log^k n * log log n)` average-case time. -/
theorem theorem_lcs_hamming {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cs > (0 : ℝ), ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n nx ny k : ℕ}, 4 ≤ n → nx ≤ n → ny ≤ n → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        let lam := Nat.ceil (α * Real.logb σ n)
        let W := Nat.clog 2 (σ + 1) * lam
        (∀ (xy : Fin (nx + ny) → Fin σ) (seed : Fin (2 ^ (W - 1))),
          let x := (toWord xy).take nx
          let y := (toWord xy).drop nx
          let r := solveLcsHamming σ k lam x y seed
          (∃ h1 : r.lamXY.length = nx,
            ∀ i (hi : i < nx), r.lamXY[i]'(h1 ▸ hi) = lambdaHamming k x y i) ∧
          (∃ h2 : r.lamYX.length = ny,
            ∀ j (hj : j < ny), r.lamYX[j]'(h2 ▸ hj) = lambdaHamming k y x j) ∧
          r.dist = acsDist (lambdaHamming k x y) (lambdaHamming k y x)
            (lambdaHamming k x x) (lambdaHamming k y y) nx ny ∧
          r.lcs = lcsWithErrors (lambdaHamming k x y) nx ∧
          (r.extraSpace : ℝ) ≤ Cs * (n : ℝ)) ∧
        jointExpect σ (nx + ny) W (fun xy seed =>
            ((solveLcsHamming σ k lam ((toWord xy).take nx) ((toWord xy).drop nx) seed).steps :
              ℝ)) ≤
          Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) *
            (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨α, hα, hdecay⟩ := expected_longIndepPairs_edit_both_decay (σ := σ) hσ 2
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
  set Cdir : ℝ := 12 * (P0 : ℝ) + 62 * CW + 55
  set Cs : ℝ := 25 * CW + 46
  set Ct : ℝ := 2 * Cdir + 2 * CQ + 34
  refine ⟨c, by linarith, Ct, by positivity, Cs, by positivity, α, hα, ?_⟩
  intro n nx ny k hn hnx hny hk hk_le
  dsimp only
  let lam := Nat.ceil (α * Real.logb σ n)
  let W := b * lam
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
  have hreg := regime_factorial_domination hn hk hk_le
  have hlam_le : (lam : ℝ) ≤ (α + 1) * Real.logb 2 n := by
    have h1 := (Nat.ceil_lt_add_one (a := α * Real.logb σ n) (by positivity)).le
    have h2 : Real.logb σ n ≤ Real.logb 2 n := logb_sigma_le_logb_two hσ hn
    nlinarith
  have hW_le : (W : ℝ) ≤ CW * Real.logb 2 n := by
    have : (W : ℝ) = (b : ℝ) * (lam : ℝ) := by simp [W]
    rw [this]; dsimp only [CW]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlam_le (by positivity)
  have hdom_ge1 : (1 : ℝ) ≤ (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
      Real.logb 2 (Real.logb 2 n) := by
    have hck : (1 : ℝ) ≤ c ^ k := one_le_pow₀ hc_ge1
    have h1 : (1 : ℝ) ≤ (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by
      have : (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k =
          c ^ k * ((Real.logb 2 n) ^ k / (k.factorial : ℝ)) := by ring
      rw [this]
      exact one_le_mul_of_one_le_of_one_le hck hreg.2
    exact one_le_mul_of_one_le_of_one_le h1 hloglog
  have hlen_xy : ∀ xy : Fin (nx + ny) → Fin σ,
      ((toWord xy).take nx).length = nx ∧ ((toWord xy).drop nx).length = ny := fun xy =>
    ⟨by simp [length_toWord], by simp [length_toWord]⟩
  constructor
  · intro xy seed
    have ⟨hlx, hly⟩ := hlen_xy xy
    have hsp := solveLcsHamming_spec (k := k) (by omega) hlam_pos
      ((toWord xy).take nx) ((toWord xy).drop nx) seed
    have hb1 := solveLambdaHamming_dir_bounds (k := k) hσ hn hlam_pos hCW hW_le
      ((toWord xy).take nx) ((toWord xy).drop nx) (by omega) (by omega) seed
    have hb2 := solveLambdaHamming_dir_bounds (k := k) hσ hn hlam_pos hCW hW_le
      ((toWord xy).drop nx) ((toWord xy).take nx) (by omega) (by omega) seed
    refine ⟨by simpa [hlx] using hsp.1, by simpa [hly] using hsp.2.1,
      by simpa [hlx, hly] using hsp.2.2.1, by simpa [hlx] using hsp.2.2.2, ?_⟩
    have hsp_eq : ((solveLcsHamming σ k lam ((toWord xy).take nx)
          ((toWord xy).drop nx) seed).extraSpace : ℝ) =
        max ((solveLambdaHamming σ k lam ((toWord xy).take nx)
              ((toWord xy).drop nx) seed).extraSpace : ℝ)
            ((solveLambdaHamming σ k lam ((toWord xy).drop nx)
              ((toWord xy).take nx) seed).extraSpace : ℝ) + 4 := by
      rw [solveLcsHamming_extraSpace_eq]; push_cast; rfl
    rw [hsp_eq]
    have hmax : max _ _ ≤ (25 * CW + 45) * (n : ℝ) := max_le hb1.1 hb2.1
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [Cs]; linarith
  · let qlistXY (xy : Fin (nx + ny) → Fin σ) : List (List (Fin σ)) :=
      (List.range nx).flatMap fun i => hammingBall k ((((toWord xy).take nx).drop i).take lam)
    let qlistYX (xy : Fin (nx + ny) → Fin σ) : List (List (Fin σ)) :=
      (List.range ny).flatMap fun j => hammingBall k ((((toWord xy).drop nx).drop j).take lam)
    let qcostXY (xy : Fin (nx + ny) → Fin σ) (seed : Fin (2 ^ (W - 1))) (z : List (Fin σ)) : ℝ :=
      let y := (toWord xy).drop nx
      let wordsY := (List.range ny).map fun j => y.drop j
      let sorted := buildSortedPacked σ lam wordsY
      let trie := buildYFastTrie W sorted seed
      ((queryBestOutside σ lam sorted trie seed (buildRedirectTable ny ∅) z).2 : ℝ)
    let qcostYX (xy : Fin (nx + ny) → Fin σ) (seed : Fin (2 ^ (W - 1))) (z : List (Fin σ)) : ℝ :=
      let x := (toWord xy).take nx
      let wordsX := (List.range nx).map fun i => x.drop i
      let sorted := buildSortedPacked σ lam wordsX
      let trie := buildYFastTrie W sorted seed
      ((queryBestOutside σ lam sorted trie seed (buildRedirectTable nx ∅) z).2 : ℝ)
    have hball_sum_le : ∀ (w : List (Fin σ)), w.length ≤ n →
        ((((List.range w.length).flatMap fun i =>
            hammingBall k ((w.drop i).take lam)).length : ℕ) : ℝ) ≤
          (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by
      intro w hw
      have hlen_each : ∀ i ∈ List.range w.length,
          (hammingBall k ((w.drop i).take lam)).length * k.factorial ≤ (2 * σ * (lam + k)) ^ k := by
        intro i _
        have h1 := hammingBall_length_factorial_le (by omega : 1 ≤ σ) k ((w.drop i).take lam)
        have htk : ((w.drop i).take lam).length ≤ lam := List.length_take_le _ _
        exact h1.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) k)
      have hsum_nat : ((List.range w.length).flatMap fun i =>
          hammingBall k ((w.drop i).take lam)).length * k.factorial ≤
          n * (2 * σ * (lam + k)) ^ k := by
        rw [List.length_flatMap]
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
        have h1 := hmul (List.range w.length)
          (fun i => (hammingBall k ((w.drop i).take lam)).length)
          ((2 * σ * (lam + k)) ^ k) hlen_each
        simp only [List.length_range] at h1
        exact h1.trans (Nat.mul_le_mul_right _ hw)
      have hbase_le : (2 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))) ≤ c * Real.logb 2 n := by
        have hsum_lk : (lam : ℝ) + (k : ℝ) ≤ (α + 2) * Real.logb 2 n := by
          linarith [hlam_le, hreg.1]
        calc
          2 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))
              ≤ 2 * (σ : ℝ) * ((α + 2) * Real.logb 2 n) :=
            mul_le_mul_of_nonneg_left hsum_lk (by positivity)
          _ = c * Real.logb 2 n := by dsimp only [c]; ring
      have hsumR : (((List.range w.length).flatMap fun i =>
            hammingBall k ((w.drop i).take lam)).length : ℝ) * (k.factorial : ℝ) ≤
          (n : ℝ) * (c * Real.logb 2 n) ^ k := by
        have h1 : (((List.range w.length).flatMap fun i =>
              hammingBall k ((w.drop i).take lam)).length : ℝ) * (k.factorial : ℝ) ≤
            (n : ℝ) * (2 * (σ : ℝ) * ((lam : ℝ) + (k : ℝ))) ^ k := by exact_mod_cast hsum_nat
        exact h1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hbase_le k) (by positivity))
      rw [mul_pow] at hsumR
      calc
        (((List.range w.length).flatMap fun i => hammingBall k ((w.drop i).take lam)).length : ℝ)
            ≤ (n : ℝ) * (c ^ k * (Real.logb 2 n) ^ k) / (k.factorial : ℝ) :=
          (le_div_iff₀ (by positivity)).mpr hsumR
        _ = (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by ring
    have hstep_le : ∀ (xy : Fin (nx + ny) → Fin σ) (seed : Fin (2 ^ (W - 1))),
        ((solveLcsHamming σ k lam ((toWord xy).take nx) ((toWord xy).drop nx) seed).steps : ℝ) ≤
          ((2 * Cdir + 10) * (n : ℝ) + ((qlistXY xy).map (qcostXY xy seed)).sum) +
          (((qlistYX xy).map (qcostYX xy seed)).sum +
            ((longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) * (3 * (n : ℝ) ^ 2) +
              (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) * (3 * (n : ℝ) ^ 2))) := by
      intro xy seed
      have ⟨hlx, hly⟩ := hlen_xy xy
      have hb1 := (solveLambdaHamming_dir_bounds (k := k) hσ hn hlam_pos hCW hW_le
        ((toWord xy).take nx) ((toWord xy).drop nx) (by omega) (by omega) seed).2
      have hb2 := (solveLambdaHamming_dir_bounds (k := k) hσ hn hlam_pos hCW hW_le
        ((toWord xy).drop nx) ((toWord xy).take nx) (by omega) (by omega) seed).2
      have hcard := card_long_lambdaHamming_le (k := k) hlam_pos xy
      have hc1 : (((Finset.range ((toWord xy).take nx).length).filter
          fun i => lam ≤ lambdaHamming k ((toWord xy).take nx) ((toWord xy).drop nx) i).card : ℝ) ≤
          (longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) := by
        rw [hlx]; exact_mod_cast hcard.1
      have hc2 : (((Finset.range ((toWord xy).drop nx).length).filter
          fun j => lam ≤ lambdaHamming k ((toWord xy).drop nx) ((toWord xy).take nx) j).card : ℝ) ≤
          (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) := by
        rw [hly]; exact_mod_cast hcard.2
      have hq1 : (((List.range ((toWord xy).take nx).length).flatMap fun i =>
          (hammingBall k ((((toWord xy).take nx).drop i).take lam)).map fun z =>
            (queryBestOutside σ lam
              (buildSortedPacked σ lam ((List.range ((toWord xy).drop nx).length).map
                fun j => ((toWord xy).drop nx).drop j))
              (buildYFastTrie W
                (buildSortedPacked σ lam ((List.range ((toWord xy).drop nx).length).map
                  fun j => ((toWord xy).drop nx).drop j)) seed)
              seed (buildRedirectTable ((toWord xy).drop nx).length ∅) z).2).sum : ℝ) =
          ((qlistXY xy).map (qcostXY xy seed)).sum := by
        rw [hlx, hly]
        have hmap : (qlistXY xy).map (qcostXY xy seed) =
            ((List.range nx).flatMap fun i =>
              (hammingBall k ((((toWord xy).take nx).drop i).take lam)).map fun z =>
                (queryBestOutside σ lam
                  (buildSortedPacked σ lam ((List.range ny).map
                    fun j => ((toWord xy).drop nx).drop j))
                  (buildYFastTrie W
                    (buildSortedPacked σ lam ((List.range ny).map
                      fun j => ((toWord xy).drop nx).drop j)) seed)
                  seed (buildRedirectTable ny ∅) z).2).map (fun t : ℕ => (t : ℝ)) := by
          simp [qlistXY, qcostXY, List.map_flatMap, List.map_map, Function.comp_def]
        rw [hmap, ← Nat.cast_list_sum]
      have hq2 : (((List.range ((toWord xy).drop nx).length).flatMap fun j =>
          (hammingBall k ((((toWord xy).drop nx).drop j).take lam)).map fun z =>
            (queryBestOutside σ lam
              (buildSortedPacked σ lam ((List.range ((toWord xy).take nx).length).map
                fun i => ((toWord xy).take nx).drop i))
              (buildYFastTrie W
                (buildSortedPacked σ lam ((List.range ((toWord xy).take nx).length).map
                  fun i => ((toWord xy).take nx).drop i)) seed)
              seed (buildRedirectTable ((toWord xy).take nx).length ∅) z).2).sum : ℝ) =
          ((qlistYX xy).map (qcostYX xy seed)).sum := by
        rw [hlx, hly]
        have hmap : (qlistYX xy).map (qcostYX xy seed) =
            ((List.range ny).flatMap fun j =>
              (hammingBall k ((((toWord xy).drop nx).drop j).take lam)).map fun z =>
                (queryBestOutside σ lam
                  (buildSortedPacked σ lam ((List.range nx).map
                    fun i => ((toWord xy).take nx).drop i))
                  (buildYFastTrie W
                    (buildSortedPacked σ lam ((List.range nx).map
                      fun i => ((toWord xy).take nx).drop i)) seed)
                  seed (buildRedirectTable nx ∅) z).2).map (fun t : ℕ => (t : ℝ)) := by
          simp [qlistYX, qcostYX, List.map_flatMap, List.map_map, Function.comp_def]
        rw [hmap, ← Nat.cast_list_sum]
      have hst_eq : ((solveLcsHamming σ k lam ((toWord xy).take nx)
            ((toWord xy).drop nx) seed).steps : ℝ) =
          ((solveLambdaHamming σ k lam ((toWord xy).take nx)
            ((toWord xy).drop nx) seed).steps : ℝ) +
          ((solveLambdaHamming σ k lam ((toWord xy).drop nx)
            ((toWord xy).take nx) seed).steps : ℝ) +
          (3 * ((nx : ℝ) + (ny : ℝ)) + 10) := by
        rw [solveLcsHamming_steps_eq, hlx, hly]; push_cast; rfl
      rw [hst_eq]
      rw [hq1] at hb1; rw [hq2] at hb2
      have h3nn : (0 : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by positivity
      have hfb1 := mul_le_mul_of_nonneg_right hc1 h3nn
      have hfb2 := mul_le_mul_of_nonneg_right hc2 h3nn
      have hnxR : (nx : ℝ) ≤ n := by exact_mod_cast hnx
      have hnyR : (ny : ℝ) ≤ n := by exact_mod_cast hny
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      dsimp only [Cdir, P0] at hb1 hb2 ⊢
      linarith
    have hqXY_exp : jointExpect σ (nx + ny) W
        (fun xy seed => ((qlistXY xy).map (qcostXY xy seed)).sum) ≤
        CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
          Real.logb 2 (Real.logb 2 n) := by
      have h1 := jointExpect_list_sum σ (nx + ny) W qlistXY qcostXY
        (B := CQ * Real.logb 2 (Real.logb 2 n))
        (fun xy z _ =>
          (expected_queryBestOutside_cost_le (by omega) hlam_pos _ _ z).trans
            (queryCost_le_const_mul_loglog hn hCW hW_le))
      refine h1.trans ?_
      have hconst : stringExpect σ (nx + ny) (fun xy =>
            ((qlistXY xy).length : ℝ) * (CQ * Real.logb 2 (Real.logb 2 n))) ≤
          stringExpect σ (nx + ny) (fun _ =>
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) := by
        refine stringExpect_mono fun xy => ?_
        have hl := hball_sum_le ((toWord xy).take nx) (by rw [(hlen_xy xy).1]; exact hnx)
        rw [(hlen_xy xy).1] at hl
        have hmul := mul_le_mul_of_nonneg_right hl (show 0 ≤ CQ * Real.logb 2 (Real.logb 2 n) by
          positivity)
        linarith
      simpa [stringExpect_const] using hconst
    have hqYX_exp : jointExpect σ (nx + ny) W
        (fun xy seed => ((qlistYX xy).map (qcostYX xy seed)).sum) ≤
        CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
          Real.logb 2 (Real.logb 2 n) := by
      have h1 := jointExpect_list_sum σ (nx + ny) W qlistYX qcostYX
        (B := CQ * Real.logb 2 (Real.logb 2 n))
        (fun xy z _ =>
          (expected_queryBestOutside_cost_le (by omega) hlam_pos _ _ z).trans
            (queryCost_le_const_mul_loglog hn hCW hW_le))
      refine h1.trans ?_
      have hconst : stringExpect σ (nx + ny) (fun xy =>
            ((qlistYX xy).length : ℝ) * (CQ * Real.logb 2 (Real.logb 2 n))) ≤
          stringExpect σ (nx + ny) (fun _ =>
            CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) := by
        refine stringExpect_mono fun xy => ?_
        have hl := hball_sum_le ((toWord xy).drop nx) (by rw [(hlen_xy xy).2]; exact hny)
        rw [(hlen_xy xy).2] at hl
        have hmul := mul_le_mul_of_nonneg_right hl (show 0 ≤ CQ * Real.logb 2 (Real.logb 2 n) by
          positivity)
        linarith
      simpa [stringExpect_const] using hconst
    obtain ⟨hdec1, hdec2⟩ := hdecay hn hnx hny hk hk_le
    have hfb1_exp : jointExpect σ (nx + ny) W (fun xy _ =>
        (longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) * (3 * (n : ℝ) ^ 2)) ≤
        12 * (n : ℝ) := by
      rw [jointExpect_seed_indep]
      have hcomm : (fun xy : Fin (nx + ny) → Fin σ =>
          (longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) * (3 * (n : ℝ) ^ 2)) =
          fun xy => (3 * (n : ℝ) ^ 2) *
            (longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) := by
        funext xy; ring
      rw [hcomm, stringExpect_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hdec1 (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) ^ 2)
      have hn_pos : (0 : ℝ) < n := by positivity
      have h2 : (3 * (n : ℝ) ^ 2) * (4 / (n : ℝ) ^ 2) = 12 := by field_simp; ring
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hfb2_exp : jointExpect σ (nx + ny) W (fun xy _ =>
        (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) * (3 * (n : ℝ) ^ 2)) ≤
        12 * (n : ℝ) := by
      rw [jointExpect_seed_indep]
      have hcomm : (fun xy : Fin (nx + ny) → Fin σ =>
          (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) * (3 * (n : ℝ) ^ 2)) =
          fun xy => (3 * (n : ℝ) ^ 2) *
            (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) := by
        funext xy; ring
      rw [hcomm, stringExpect_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hdec2 (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) ^ 2)
      have hn_pos : (0 : ℝ) < n := by positivity
      have h2 : (3 * (n : ℝ) ^ 2) * (4 / (n : ℝ) ^ 2) = 12 := by field_simp; ring
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hdom_mul : (2 * Cdir + 34) * (n : ℝ) ≤ (2 * Cdir + 34) * (n : ℝ) *
        ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n)) :=
      le_mul_of_one_le_right (by positivity) hdom_ge1
    calc
      jointExpect σ (nx + ny) W (fun xy seed =>
          ((solveLcsHamming σ k lam ((toWord xy).take nx) ((toWord xy).drop nx) seed).steps : ℝ))
          ≤ jointExpect σ (nx + ny) W (fun xy seed =>
              ((2 * Cdir + 10) * (n : ℝ) + ((qlistXY xy).map (qcostXY xy seed)).sum) +
              (((qlistYX xy).map (qcostYX xy seed)).sum +
                ((longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) * (3 * (n : ℝ) ^ 2) +
                  (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) *
                    (3 * (n : ℝ) ^ 2)))) :=
        jointExpect_le σ (nx + ny) W hstep_le
      _ = (2 * Cdir + 10) * (n : ℝ) +
            jointExpect σ (nx + ny) W (fun xy seed => ((qlistXY xy).map (qcostXY xy seed)).sum) +
            jointExpect σ (nx + ny) W (fun xy seed => ((qlistYX xy).map (qcostYX xy seed)).sum) +
            jointExpect σ (nx + ny) W (fun xy _ =>
              (longIndepPairsEdit (nx := nx) (ny := ny) k lam xy : ℝ) * (3 * (n : ℝ) ^ 2)) +
            jointExpect σ (nx + ny) W (fun xy _ =>
              (longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy : ℝ) * (3 * (n : ℝ) ^ 2)) := by
        rw [jointExpect_add, jointExpect_add, jointExpect_add, jointExpect_add, jointExpect_const]
        ring
      _ ≤ (2 * Cdir + 34) * (n : ℝ) +
            2 * CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n) := by linarith
      _ ≤ (2 * Cdir + 34) * (n : ℝ) * ((c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n)) +
            2 * CQ * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
              Real.logb 2 (Real.logb 2 n) := by linarith
      _ = Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
            Real.logb 2 (Real.logb 2 n) := by dsimp only [Ct]; ring

end LCSMainTheorems

end Papers.arxiv_1801_04425
