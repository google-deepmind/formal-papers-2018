module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Childs, Aaron Ostrander, Yuan Su,
   "Faster quantum simulation by randomization", arXiv:1805.08385,
   https://arxiv.org/abs/1805.08385, DOI: https://doi.org/10.22331/q-2019-09-02-182. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1805_08385.SuzukiStages

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Suzuki order-`2k` accuracy, degenerate term bounds, and fixed-order error bounds

This module formalizes Section 4 (Lemmas 3 and 4) of Childs–Ostrander–Su (`arXiv:1805.08385`),
together with an unconditional proof of Suzuki's `(2k)`th-order accuracy theorem for permuted
product formulas `S₂ₖ^σ`:
- palindromic cancellation and inductive proof that `S₂ₖ^σ(λ)` agrees with `V(λ)` through order
  `2k` (`permutedSuzuki_taylorTerm_eq_ideal`);
- **Lemma 4** (`lem:degbound`, `eq:degideal`, `eq:degavg`): spectral-norm upper bounds on the
  `s`th-order degenerate terms of `V(λ)` and the average evolution `eq:avg`;
- **Lemma 3** (`lem:bterm`, `eq:stronger`, `eq:rand_fix`): fixed-order spectral-norm error bound
  for `V(λ) - (1/L!) ∑_σ S₂ₖ^σ(λ)`, plus the individual permuted fixed-order error bound used in
  Theorem 2.

## Main results

* `Papers.arxiv_1805_08385.permutedSuzuki_taylorTerm_eq_ideal`: Suzuki's `(2k)`th-order
  accuracy for `S₂ₖ^σ(λ)`.
* `Papers.arxiv_1805_08385.idealDegTerm_norm_le`: Lemma 4 (`eq:degideal`), degenerate-term
  bound for `V(λ)`.
* `Papers.arxiv_1805_08385.avgDegTerm_norm_le`: Lemma 4 (`eq:degavg`), degenerate-term bound
  for the average evolution `eq:avg`.
* `Papers.arxiv_1805_08385.avg_suzuki_fixed_order_error_bound_stronger`: intermediate bound
  `eq:stronger` in the proof of Lemma 3.
* `Papers.arxiv_1805_08385.avg_suzuki_fixed_order_error_bound`: Lemma 3 (`lem:bterm`).
* `Papers.arxiv_1805_08385.stage_suzuki_fixed_order_error_bound`: individual permuted Suzuki
  fixed-order error bound (Eq. (586)–(591)).
-/

public section

namespace Papers.arxiv_1805_08385

open scoped Matrix Matrix.Norms.L2Operator

section SuzukiOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Cauchy product of two formal matrix sequences. -/
private def cauchyProd (a b : ℕ → Matrix d d ℂ) (s : ℕ) : Matrix d d ℂ :=
  ∑ i ∈ Finset.range (s + 1), a i * b (s - i)

/-- Reversing and negating a factor list cancels `taylorTermList` to `δ_{s, 0}`. -/
private theorem taylorTermList_append_neg_reverse (factors : List (Matrix d d ℂ)) (s : ℕ) :
    taylorTermList (factors ++ (factors.reverse.map ((-1 : ℂ) • ·))) s =
      if s = 0 then 1 else 0 := by
  induction factors generalizing s with
  | nil => simp [taylorTermList_nil]
  | cons A rest ih =>
    have hrew :
        ((A :: rest) ++ ((A :: rest).reverse.map ((-1 : ℂ) • ·))) =
          [A] ++ (rest ++ (rest.reverse.map ((-1 : ℂ) • ·))) ++ [(-1 : ℂ) • A] := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrew, taylorTermList_append]
    have hleft : ∀ k : ℕ,
        taylorTermList ([A] ++ (rest ++ (rest.reverse.map ((-1 : ℂ) • ·)))) k =
          taylorTermList [A] k := by
      intro k
      rw [taylorTermList_append]
      rw [Finset.sum_eq_single k]
      · rw [Nat.sub_self, ih 0]
        simp
      · intro i hi hne
        have hsub : k - i ≠ 0 := by
          have := Finset.mem_range.mp hi
          omega
        rw [ih (k - i)]
        simp [hsub]
      · intro hk
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
    have hsum :
        (∑ i ∈ Finset.range (s + 1),
          taylorTermList ([A] ++ (rest ++ (rest.reverse.map ((-1 : ℂ) • ·)))) i *
            taylorTermList [(-1 : ℂ) • A] (s - i)) =
        (Nat.factorial s : ℂ)⁻¹ •
          ((∑ i ∈ Finset.range (s + 1),
            (1 : ℂ) ^ i * (-1 : ℂ) ^ (s - i) * (s.choose i : ℂ)) • A ^ s) := by
      rw [smul_smul, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hleft i, taylorTermList_singleton, taylorTermList_singleton, smul_pow,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul,
        ← pow_add, Nat.add_sub_of_le his]
      congr 1
      have hchoose :
          (s.choose i : ℂ) * (Nat.factorial i : ℂ) * (Nat.factorial (s - i) : ℂ) =
            (Nat.factorial s : ℂ) := by
        have := Nat.choose_mul_factorial_mul_factorial his
        exact_mod_cast this
      have hi_ne : (Nat.factorial i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hsi_ne : (Nat.factorial (s - i) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - i))
      have hs_ne : (Nat.factorial s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      rw [one_pow, one_mul]
      field_simp
      rw [← hchoose]
      ring
    rw [hsum, ← add_pow]
    cases s with
    | zero => simp
    | succ s => simp

/-- Even-order boost for palindromic factor lists: if `factors.reverse = factors` and
`taylorTermList factors s = (s!)⁻¹ • H^s` for all `s < 2k` (`k ≥ 1`), then the same holds at
`s = 2k`. -/
private theorem taylorTermList_even_step_of_palindrome {factors : List (Matrix d d ℂ)}
    (hpal : factors.reverse = factors) (H : Matrix d d ℂ) {k : ℕ} (hk : 1 ≤ k)
    (hmatch : ∀ s < 2 * k, taylorTermList factors s = (Nat.factorial s : ℂ)⁻¹ • H ^ s) :
    taylorTermList factors (2 * k) = (Nat.factorial (2 * k) : ℂ)⁻¹ • H ^ (2 * k) := by
  have h1 := taylorTermList_append_neg_reverse factors (2 * k)
  have h2 := taylorTermList_append_neg_reverse [H] (2 * k)
  have h2k_ne : 2 * k ≠ 0 := by omega
  simp only [h2k_ne, ↓reduceIte] at h1 h2
  rw [taylorTermList_append, hpal] at h1
  rw [taylorTermList_append, List.reverse_singleton] at h2
  simp_rw [taylorTermList_map_smul, taylorTermList_singleton] at h1 h2
  have hdiff :
      (∑ i ∈ Finset.range (2 * k + 1),
        (taylorTermList factors i * ((-1 : ℂ) ^ (2 * k - i) • taylorTermList factors (2 * k - i)) -
          ((Nat.factorial i : ℂ)⁻¹ • H ^ i) *
            ((-1 : ℂ) ^ (2 * k - i) • ((Nat.factorial (2 * k - i) : ℂ)⁻¹ • H ^ (2 * k - i))))) =
        0 := by
    rw [Finset.sum_sub_distrib, h1, h2, sub_self]
  have hsplit : ∀ f : ℕ → Matrix d d ℂ,
      (∑ i ∈ Finset.range (2 * k + 1), f i) =
        f 0 + f (2 * k) + ∑ i ∈ Finset.Ico 1 (2 * k), f i := by
    intro f
    rw [Finset.sum_range_succ, Finset.range_eq_Ico]
    have hIco : Finset.Ico 0 (2 * k) = insert 0 (Finset.Ico 1 (2 * k)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp)]
    abel
  rw [hsplit] at hdiff
  have hmid :
      (∑ i ∈ Finset.Ico 1 (2 * k),
        (taylorTermList factors i * ((-1 : ℂ) ^ (2 * k - i) • taylorTermList factors (2 * k - i)) -
          ((Nat.factorial i : ℂ)⁻¹ • H ^ i) *
            ((-1 : ℂ) ^ (2 * k - i) •
              ((Nat.factorial (2 * k - i) : ℂ)⁻¹ • H ^ (2 * k - i))))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_Ico] at hi
    rw [hmatch i hi.2, hmatch (2 * k - i) (by omega), sub_self]
  rw [hmid, add_zero] at hdiff
  have heven : (-1 : ℂ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, two_mul k⟩
  simp only [Nat.sub_zero, Nat.sub_self, heven, pow_zero, one_smul, taylorTermList_zero,
    Nat.factorial_zero, Nat.cast_one, inv_one, Matrix.one_mul, Matrix.mul_one] at hdiff
  have h2eq : (2 : ℂ) • (taylorTermList factors (2 * k) -
      (Nat.factorial (2 * k) : ℂ)⁻¹ • H ^ (2 * k)) = 0 := by
    rw [two_smul]
    exact hdiff
  have hsub0 : taylorTermList factors (2 * k) -
      (Nat.factorial (2 * k) : ℂ)⁻¹ • H ^ (2 * k) = 0 := by
    have := congrArg (fun M => ((2 : ℂ)⁻¹) • M) h2eq
    simpa [smul_smul] using this
  exact sub_eq_zero.mp hsub0

/-- Matching and next-order error additivity for Cauchy products of sequences starting with `1`. -/
private theorem cauchyProd_match_and_next {a₀ b₀ a₁ b₁ : ℕ → Matrix d d ℂ} {n : ℕ}
    (ha0 : a₀ 0 = 1) (hb0 : b₀ 0 = 1) (ha1 : a₁ 0 = 1) (hb1 : b₁ 0 = 1)
    (ha : ∀ i ≤ n, a₀ i = a₁ i) (hb : ∀ i ≤ n, b₀ i = b₁ i) :
    (∀ s ≤ n, cauchyProd a₀ b₀ s = cauchyProd a₁ b₁ s) ∧
      cauchyProd a₀ b₀ (n + 1) - cauchyProd a₁ b₁ (n + 1) =
        (a₀ (n + 1) - a₁ (n + 1)) + (b₀ (n + 1) - b₁ (n + 1)) := by
  constructor
  · intro s hs
    unfold cauchyProd
    refine Finset.sum_congr rfl fun i hi => ?_
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ha i (his.trans hs), hb (s - i) (by omega)]
  · unfold cauchyProd
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ]
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hmid :
        (∑ i ∈ Finset.Ico 1 (n + 1), (a₀ i * b₀ (n + 1 - i) - a₁ i * b₁ (n + 1 - i))) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      rw [ha i (by omega), hb (n + 1 - i) (by omega), sub_self]
    rw [hmid, add_zero]
    simp only [Nat.sub_zero, Nat.sub_self, ha0, hb0, ha1, hb1, Matrix.one_mul, Matrix.mul_one]
    abel

/-- Cauchy product of exponential series of scalar multiples of the same matrix `H`. -/
private theorem cauchyProd_exp_smul (H : Matrix d d ℂ) (c₁ c₂ : ℂ) (s : ℕ) :
    cauchyProd (fun i => (Nat.factorial i : ℂ)⁻¹ • (c₁ • H) ^ i)
      (fun j => (Nat.factorial j : ℂ)⁻¹ • (c₂ • H) ^ j) s =
      (Nat.factorial s : ℂ)⁻¹ • ((c₁ + c₂) • H) ^ s := by
  unfold cauchyProd
  rw [smul_pow, add_pow, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  dsimp only
  rw [smul_pow, smul_pow, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, smul_smul, smul_smul, ← pow_add, Nat.add_sub_of_le his]
  congr 1
  have hchoose :
      (s.choose i : ℂ) * (Nat.factorial i : ℂ) * (Nat.factorial (s - i) : ℂ) =
        (Nat.factorial s : ℂ) := by
    have := Nat.choose_mul_factorial_mul_factorial his
    exact_mod_cast this
  have hi_ne : (Nat.factorial i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hsi_ne : (Nat.factorial (s - i) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - i))
  have hs_ne : (Nat.factorial s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  field_simp
  rw [← hchoose]
  ring

/-- **Suzuki's `(2k)`th-order accuracy theorem**: for every `k ≥ 1`, permutation `σ ∈ Sym(L)`,
matrices `{H_j}_{j=1}^L`, `λ ∈ ℂ`, and order `s ≤ 2k`, the `s`th-order Taylor term of
`S₂ₖ^σ(λ)` equals the `s`th-order Taylor term of `V(λ)`. -/
theorem permutedSuzuki_taylorTerm_eq_ideal {L k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) {s : ℕ} (hs : s ≤ 2 * k) :
    stageTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam s =
      idealTaylorTerm H lam s := by
  rw [stageTaylorTerm_eq, idealTaylorTerm_eq, stageFactors_suzuki_eq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  clear hk
  revert s lam
  induction m with
  | zero =>
    intro lam s hs
    let l := stageListFactors (suzukiStageList 0) σ H lam
    have hpal : l.reverse = l := stageListFactors_suzuki_reverse 0 σ H lam
    have hlt2 : ∀ j < 2 * 1,
        taylorTermList l j = (Nat.factorial j : ℂ)⁻¹ • (lam • ∑ i : Fin L, H i) ^ j := by
      intro j hj
      interval_cases j
      · simp [taylorTermList_zero]
      · rw [taylorTermList_one]
        have hsum_l : l.sum = lam • ∑ i : Fin L, H i := by
          simp only [l, suzukiStageList_zero, stageListFactors_eq, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.sum_append, Bool.false_eq_true, ↓reduceIte]
          have h1 :
              ((List.finRange L).map fun b => (((1 / 2 : ℝ) : ℂ) * lam) • H (σ b)).sum =
                (((1 / 2 : ℝ) : ℂ) * lam) • ∑ i : Fin L, H i := by
            have hperm : (∑ i : Fin L, H (σ i)) = ∑ i : Fin L, H i :=
              Fintype.sum_equiv σ _ _ fun _ => rfl
            rw [← hperm, Fin.sum_univ_def]
            clear hperm
            induction (List.finRange L) with
            | nil => simp
            | cons a rest ihr => simp only [List.map_cons, List.sum_cons, ihr, smul_add]
          have h2 :
              ((List.finRange L).map fun b => (((1 / 2 : ℝ) : ℂ) * lam) • H (σ b.rev)).sum =
                (((1 / 2 : ℝ) : ℂ) * lam) • ∑ i : Fin L, H i := by
            have hperm : (∑ i : Fin L, H (σ i.rev)) = ∑ i : Fin L, H i :=
              Fintype.sum_equiv (Fin.revPerm.trans σ) _ _ fun _ => rfl
            rw [← hperm, Fin.sum_univ_def]
            clear hperm
            induction (List.finRange L) with
            | nil => simp
            | cons a rest ihr => simp only [List.map_cons, List.sum_cons, ihr, smul_add]
          rw [h1, h2, ← add_smul]
          congr 1
          push_cast
          ring
        simp [hsum_l]
    rcases lt_or_eq_of_le hs with hlt | rfl
    · exact hlt2 s hlt
    · exact taylorTermList_even_step_of_palindrome hpal (lam • ∑ i : Fin L, H i) le_rfl hlt2
  | succ m ih =>
    intro lam s hs
    let p : ℝ := suzukiCoeff (m + 2)
    let pC : ℂ := (p : ℂ)
    let qC : ℂ := 1 - 4 * pC
    let M : Matrix d d ℂ := lam • ∑ i : Fin L, H i
    let prev : List (Matrix d d ℂ) := stageListFactors (suzukiStageList m) σ H lam
    have hscale : ∀ c : ℝ,
        stageListFactors ((suzukiStageList m).map fun x => (c * x.1, x.2)) σ H lam =
          prev.map ((c : ℂ) • ·) := by
      intro c
      simp only [prev, stageListFactors_eq]
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun st _ => ?_
      dsimp only [Function.comp_def]
      rw [List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_def, smul_smul]
      congr 1
      push_cast
      ring
    have hcur :
        stageListFactors (suzukiStageList (m + 1)) σ H lam =
          prev.map (pC • ·) ++ prev.map (pC • ·) ++ prev.map (qC • ·) ++
            prev.map (pC • ·) ++ prev.map (pC • ·) := by
      rw [suzukiStageList_succ]
      simp only [stageListFactors_eq, List.flatMap_append]
      have hp := hscale p
      have hq := hscale (1 - 4 * p)
      simp only [stageListFactors_eq] at hp hq
      have hqC : ((1 - 4 * p : ℝ) : ℂ) = qC := by simp [qC, pC]
      rw [hp, hq, hqC]
    let f : ℕ → Matrix d d ℂ := taylorTermList prev
    let v : ℕ → Matrix d d ℂ := fun j => (Nat.factorial j : ℂ)⁻¹ • M ^ j
    let fs (c : ℂ) : ℕ → Matrix d d ℂ := fun j => c ^ j • f j
    let vs (c : ℂ) : ℕ → Matrix d d ℂ := fun j => (Nat.factorial j : ℂ)⁻¹ • (c • M) ^ j
    have hfs_eq : ∀ c j, taylorTermList (prev.map (c • ·)) j = fs c j := fun c j =>
      taylorTermList_map_smul c prev j
    have hvs_eq : ∀ c j, vs c j = c ^ j • v j := fun c j => by
      simp only [vs, v, smul_pow, smul_smul, mul_comm]
    have hmatch_prev : ∀ j ≤ 2 * (m + 1), f j = v j := fun j hj => ih lam (s := j) hj
    have hfs_match : ∀ c, ∀ j ≤ 2 * (m + 1), fs c j = vs c j := fun c j hj => by
      rw [hvs_eq]
      dsimp only [fs]
      rw [hmatch_prev j hj]
    have hf0 : ∀ c, fs c 0 = 1 := fun c => by simp [fs, f, taylorTermList_zero]
    have hv0 : ∀ c, vs c 0 = 1 := fun c => by simp [vs]
    have hnext_diff : ∀ c,
        fs c (2 * (m + 1) + 1) - vs c (2 * (m + 1) + 1) =
          c ^ (2 * (m + 1) + 1) • (f (2 * (m + 1) + 1) - v (2 * (m + 1) + 1)) := by
      intro c
      rw [hvs_eq]
      dsimp only [fs]
      rw [← smul_sub]
    let g1 := cauchyProd (fs pC) (fs pC)
    let w1 := cauchyProd (vs pC) (vs pC)
    let g2 := cauchyProd g1 (fs qC)
    let w2 := cauchyProd w1 (vs qC)
    let g3 := cauchyProd g2 (fs pC)
    let w3 := cauchyProd w2 (vs pC)
    let g4 := cauchyProd g3 (fs pC)
    let w4 := cauchyProd w3 (vs pC)
    have hg4_eq : ∀ j,
        taylorTermList (stageListFactors (suzukiStageList (m + 1)) σ H lam) j = g4 j := by
      intro j
      rw [hcur]
      simp only [g4, g3, g2, g1, cauchyProd, taylorTermList_append, hfs_eq]
    have hw4_eq : ∀ j, w4 j = v j := by
      intro j
      have hw1 : ∀ i, w1 i = vs (pC + pC) i := fun i => cauchyProd_exp_smul M pC pC i
      have hw2 : ∀ i, w2 i = vs (pC + pC + qC) i := fun i => by
        change cauchyProd w1 (vs qC) i = _
        have : cauchyProd w1 (vs qC) i = cauchyProd (vs (pC + pC)) (vs qC) i := by
          unfold cauchyProd; refine Finset.sum_congr rfl fun r _ => by rw [hw1 r]
        rw [this]; exact cauchyProd_exp_smul M (pC + pC) qC i
      have hw3 : ∀ i, w3 i = vs (pC + pC + qC + pC) i := fun i => by
        change cauchyProd w2 (vs pC) i = _
        have : cauchyProd w2 (vs pC) i = cauchyProd (vs (pC + pC + qC)) (vs pC) i := by
          unfold cauchyProd; refine Finset.sum_congr rfl fun r _ => by rw [hw2 r]
        rw [this]; exact cauchyProd_exp_smul M (pC + pC + qC) pC i
      have hw4' : w4 j = vs (pC + pC + qC + pC + pC) j := by
        change cauchyProd w3 (vs pC) j = _
        have : cauchyProd w3 (vs pC) j = cauchyProd (vs (pC + pC + qC + pC)) (vs pC) j := by
          unfold cauchyProd; refine Finset.sum_congr rfl fun r _ => by rw [hw3 r]
        rw [this]; exact cauchyProd_exp_smul M (pC + pC + qC + pC) pC j
      rw [hw4']
      have hsum1 : pC + pC + qC + pC + pC = 1 := by simp [qC]; ring
      dsimp only [vs, v]
      rw [hsum1, one_smul]
    have hcp0 : ∀ {a b : ℕ → Matrix d d ℂ}, a 0 = 1 → b 0 = 1 → cauchyProd a b 0 = 1 := by
      intro a b ha hb; simp [cauchyProd, ha, hb]
    have hstep1 := cauchyProd_match_and_next (hf0 pC) (hf0 pC) (hv0 pC) (hv0 pC)
      (hfs_match pC) (hfs_match pC)
    have hstep2 := cauchyProd_match_and_next (hcp0 (hf0 pC) (hf0 pC)) (hf0 qC)
      (hcp0 (hv0 pC) (hv0 pC)) (hv0 qC) hstep1.1 (hfs_match qC)
    have hstep3 := cauchyProd_match_and_next (hcp0 (hcp0 (hf0 pC) (hf0 pC)) (hf0 qC)) (hf0 pC)
      (hcp0 (hcp0 (hv0 pC) (hv0 pC)) (hv0 qC)) (hv0 pC) hstep2.1 (hfs_match pC)
    have hstep4 := cauchyProd_match_and_next
      (hcp0 (hcp0 (hcp0 (hf0 pC) (hf0 pC)) (hf0 qC)) (hf0 pC)) (hf0 pC)
      (hcp0 (hcp0 (hcp0 (hv0 pC) (hv0 pC)) (hv0 qC)) (hv0 pC)) (hv0 pC) hstep3.1 (hfs_match pC)
    have hlt_even : ∀ j < 2 * (m + 1 + 1),
        taylorTermList (stageListFactors (suzukiStageList (m + 1)) σ H lam) j = v j := by
      intro j hj
      rw [hg4_eq j, ← hw4_eq j]
      by_cases hle : j ≤ 2 * (m + 1)
      · exact hstep4.1 j hle
      · have hjeq : j = 2 * (m + 1) + 1 := by omega
        subst hjeq
        have hdiff4 : g4 (2 * (m + 1) + 1) - w4 (2 * (m + 1) + 1) =
            (4 * pC ^ (2 * (m + 1) + 1) + qC ^ (2 * (m + 1) + 1)) •
              (f (2 * (m + 1) + 1) - v (2 * (m + 1) + 1)) := by
          have htot :
              g4 (2 * (m + 1) + 1) - w4 (2 * (m + 1) + 1) =
                (fs pC (2 * (m + 1) + 1) - vs pC (2 * (m + 1) + 1)) +
                (fs pC (2 * (m + 1) + 1) - vs pC (2 * (m + 1) + 1)) +
                (fs qC (2 * (m + 1) + 1) - vs qC (2 * (m + 1) + 1)) +
                (fs pC (2 * (m + 1) + 1) - vs pC (2 * (m + 1) + 1)) +
                (fs pC (2 * (m + 1) + 1) - vs pC (2 * (m + 1) + 1)) := by
            rw [hstep4.2, hstep3.2, hstep2.2, hstep1.2]
          rw [htot, hnext_diff pC, hnext_diff qC]
          simp only [← add_smul]
          congr 1
          ring
        have hzeroR : 4 * p ^ (2 * (m + 2) - 1) + (1 - 4 * p) ^ (2 * (m + 2) - 1) = 0 :=
          suzukiCoeff_odd_sum_eq_zero (k := m + 2) (by omega)
        have hzeroC : 4 * pC ^ (2 * (m + 1) + 1) + qC ^ (2 * (m + 1) + 1) = 0 := by
          have hexp : 2 * (m + 2) - 1 = 2 * (m + 1) + 1 := by omega
          rw [hexp] at hzeroR
          have := congrArg (fun x : ℝ => (x : ℂ)) hzeroR
          simpa [pC, qC] using this
        rw [hzeroC, zero_smul] at hdiff4
        exact sub_eq_zero.mp hdiff4
    rcases lt_or_eq_of_le hs with hlt | rfl
    · exact hlt_even s hlt
    · exact taylorTermList_even_step_of_palindrome
        (stageListFactors_suzuki_reverse (m + 1) σ H lam) M (by omega) hlt_even

end SuzukiOrder

/-! ### Lemma 4 (`lem:degbound`) and Lemma 3 (`lem:bterm`) -/

section ErrorBounds

/-- The falling factorial `L.descFactorial s` is at most `L ^ s`. -/
private theorem descFactorial_le_pow (L s : ℕ) : Nat.descFactorial L s ≤ L ^ s := by
  have hbij : Nat.descFactorial L s = Fintype.card (Fin s ↪ Fin L) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hle := Fintype.card_le_of_injective (fun m : Fin s ↪ Fin L => (m : Fin s → Fin L))
    DFunLike.coe_injective
  rw [← hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Lemma 4, part 1 (`lem:degbound`, `eq:degideal`)**:
the spectral norm of the `s`th-order degenerate term of `V(λ)` is at most
`(Λ |λ|)^s / s! * (L^s - L(L-1)⋯(L-s+1))`. -/
theorem idealDegTerm_norm_le {L : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    ‖idealDegTerm H lam s‖ ≤
      ((maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
        ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) := by
  classical
  rw [idealDegTerm_eq]
  rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
  have hcard :
      ((Finset.univ : Finset (Fin s → Fin L)).filter (fun m => ¬ Function.Injective m)).card =
        L ^ s - Nat.descFactorial L s := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s → Fin L))) Function.Injective
    have hinj :
        ((Finset.univ : Finset (Fin s → Fin L)).filter Function.Injective).card =
          Nat.descFactorial L s := by
      have hbij :
          ((Finset.univ : Finset (Fin s → Fin L)).filter Function.Injective).card =
            Fintype.card (Fin s ↪ Fin L) := by
        rw [← Finset.card_univ]
        symm
        refine Finset.card_bij (fun m _ => (m : Fin s → Fin L)) ?_ ?_ ?_
        · intro m _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.injective⟩
        · intro m₁ _ m₂ _ h; exact DFunLike.coe_injective h
        · intro m hm; exact ⟨⟨m, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩
      rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    have hall : (Finset.univ : Finset (Fin s → Fin L)).card = L ^ s := by simp
    omega
  have hdesc_le : Nat.descFactorial L s ≤ L ^ s := descFactorial_le_pow L s
  have hprod_le : ∀ m : Fin s → Fin L,
      ‖((List.finRange s).map fun i => H (m i)).prod‖ ≤ maxOpNorm H ^ s := by
    intro m
    have hgen : ∀ l : List (Fin s),
        ‖(l.map fun i => H (m i)).prod‖ ≤ maxOpNorm H ^ l.length := by
      intro l
      induction l with
      | nil => simpa using (Matrix.l2_opNorm_one_le (n := d) (𝕜 := ℂ))
      | cons a rest ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        calc
          ‖H (m a) * (rest.map fun i => H (m i)).prod‖
              ≤ ‖H (m a)‖ * ‖(rest.map fun i => H (m i)).prod‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ maxOpNorm H * maxOpNorm H ^ rest.length :=
                mul_le_mul (norm_le_maxOpNorm H (m a)) ih (norm_nonneg _) (maxOpNorm_nonneg H)
    simpa using hgen (List.finRange s)
  have hsum_le :
      ‖∑ m ∈ (Finset.univ : Finset (Fin s → Fin L)).filter (fun m => ¬ Function.Injective m),
          ((List.finRange s).map fun i => H (m i)).prod‖ ≤
        ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) * maxOpNorm H ^ s := by
    calc
      ‖∑ m ∈ (Finset.univ : Finset (Fin s → Fin L)).filter (fun m => ¬ Function.Injective m),
          ((List.finRange s).map fun i => H (m i)).prod‖
          ≤ ∑ m ∈ (Finset.univ : Finset (Fin s → Fin L)).filter (fun m => ¬ Function.Injective m),
              ‖((List.finRange s).map fun i => H (m i)).prod‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ (Finset.univ : Finset (Fin s → Fin L)).filter (fun m => ¬ Function.Injective m),
              maxOpNorm H ^ s := Finset.sum_le_sum fun m _ => hprod_le m
      _ = ((L ^ s - Nat.descFactorial L s : ℕ) : ℝ) * maxOpNorm H ^ s := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) * maxOpNorm H ^ s := by
            rw [Nat.cast_sub hdesc_le, Nat.cast_pow]
  calc
    ‖lam‖ ^ s / (Nat.factorial s : ℝ) *
        ‖∑ m ∈ (Finset.univ : Finset (Fin s → Fin L)).filter (fun m => ¬ Function.Injective m),
            ((List.finRange s).map fun i => H (m i)).prod‖
        ≤ ‖lam‖ ^ s / (Nat.factorial s : ℝ) *
            (((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) * maxOpNorm H ^ s) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
          ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) := by
          rw [mul_pow]; ring

/-- Norm bound on a single multi-index summand `stageTermOfMultiIndex` when `|q a| ≤ 1`. -/
private theorem norm_stageTermOfMultiIndex_le {κ L s : ℕ} {q : Fin κ → ℝ}
    (hq : ∀ a : Fin κ, |q a| ≤ 1) (π : Fin κ → Equiv.Perm (Fin L))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ)
    {α : Fin (κ * L) → ℕ}
    (hα : α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s) :
    ‖stageTermOfMultiIndex q π σ H lam α‖ ≤
      (maxOpNorm H * ‖lam‖) ^ s / (∏ i : Fin (κ * L), (Nat.factorial (α i) : ℝ)) := by
  rw [stageTermOfMultiIndex_eq]
  have hsum : ∑ i : Fin (κ * L), α i = s := (Finset.mem_piAntidiag.mp hα).1
  have hgen : ∀ l : List (Fin (κ * L)),
      ‖(l.map fun i =>
          let p := finProdFinEquiv.symm i
          (Nat.factorial (α i) : ℂ)⁻¹ • (((q p.1 : ℂ) * lam) • H (σ (π p.1 p.2))) ^ α i).prod‖ ≤
        (l.map fun i => (maxOpNorm H * ‖lam‖) ^ α i / (Nat.factorial (α i) : ℝ)).prod := by
    intro l
    induction l with
    | nil => simpa using (Matrix.l2_opNorm_one_le (n := d) (𝕜 := ℂ))
    | cons i rest ih =>
      simp only [List.map_cons, List.prod_cons]
      have hfac_le :
          ‖(Nat.factorial (α i) : ℂ)⁻¹ •
              (((q (finProdFinEquiv.symm i).1 : ℂ) * lam) •
                H (σ (π (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))) ^ α i‖ ≤
            (maxOpNorm H * ‖lam‖) ^ α i / (Nat.factorial (α i) : ℝ) := by
        rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hbase :
            ‖((q (finProdFinEquiv.symm i).1 : ℂ) * lam) •
                H (σ (π (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))‖ ≤
              maxOpNorm H * ‖lam‖ := by
          rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc
            |q (finProdFinEquiv.symm i).1| * ‖lam‖ *
                ‖H (σ (π (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))‖
                ≤ 1 * ‖lam‖ * maxOpNorm H := by
                  have h1 := hq (finProdFinEquiv.symm i).1
                  have h2 := norm_le_maxOpNorm H
                    (σ (π (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))
                  gcongr
            _ = maxOpNorm H * ‖lam‖ := by ring
        cases h : α i with
        | zero => simpa using (Matrix.l2_opNorm_one_le (n := d) (𝕜 := ℂ))
        | succ m =>
          exact (norm_pow_le' _ (Nat.succ_pos m)).trans
            (pow_le_pow_left₀ (norm_nonneg _) hbase _)
      calc
        ‖((Nat.factorial (α i) : ℂ)⁻¹ •
            (((q (finProdFinEquiv.symm i).1 : ℂ) * lam) •
              H (σ (π (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))) ^ α i) *
            (rest.map fun j =>
              let p := finProdFinEquiv.symm j
              (Nat.factorial (α j) : ℂ)⁻¹ •
                (((q p.1 : ℂ) * lam) • H (σ (π p.1 p.2))) ^ α j).prod‖
            ≤ ‖(Nat.factorial (α i) : ℂ)⁻¹ •
                (((q (finProdFinEquiv.symm i).1 : ℂ) * lam) •
                  H (σ (π (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))) ^ α i‖ *
              ‖(rest.map fun j =>
                let p := finProdFinEquiv.symm j
                (Nat.factorial (α j) : ℂ)⁻¹ •
                  (((q p.1 : ℂ) * lam) • H (σ (π p.1 p.2))) ^ α j).prod‖ :=
              Matrix.l2_opNorm_mul _ _
        _ ≤ ((maxOpNorm H * ‖lam‖) ^ α i / (Nat.factorial (α i) : ℝ)) *
              (rest.map fun j => (maxOpNorm H * ‖lam‖) ^ α j / (Nat.factorial (α j) : ℝ)).prod :=
              mul_le_mul hfac_le ih (norm_nonneg _)
                (div_nonneg (pow_nonneg (mul_nonneg (maxOpNorm_nonneg H) (norm_nonneg lam)) _)
                  (Nat.cast_nonneg _))
  refine (hgen (List.finRange (κ * L))).trans_eq ?_
  rw [← Fin.prod_univ_def, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum]

/-- Norm bound on the `s`th-order degenerate term of a single `stageProduct` when `|q a| ≤ 1`. -/
theorem stageDegTerm_norm_le {κ L : ℕ} {q : Fin κ → ℝ} (hq : ∀ a : Fin κ, |q a| ≤ 1)
    (π : Fin κ → Equiv.Perm (Fin L)) (σ : Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    ‖stageDegTerm q π σ H lam s‖ ≤
      (((κ : ℝ) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
        ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) := by
  rw [stageDegTerm_eq]
  have hall_sum :
      (∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s,
        (∏ i : Fin (κ * L), (Nat.factorial (α i) : ℝ))⁻¹) =
      ((κ * L : ℝ) ^ s) / (Nat.factorial s : ℝ) := by
    have hsne : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    apply mul_left_cancel₀ hsne
    rw [mul_div_cancel₀ _ hsne, Finset.mul_sum]
    have hmulti := Finset.sum_pow_eq_sum_piAntidiag
      (Finset.univ : Finset (Fin (κ * L))) (fun _ => (1 : ℝ)) s
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_pow, Finset.prod_const_one, Nat.cast_mul] at hmulti
    rw [hmulti]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hsum : ∑ i : Fin (κ * L), α i = s := (Finset.mem_piAntidiag.mp hα).1
    have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin (κ * L))) α
    rw [hsum, mul_comm] at hspec
    have hspecR :
        (Nat.multinomial Finset.univ α : ℝ) * (∏ i : Fin (κ * L), (Nat.factorial (α i) : ℝ)) =
          (Nat.factorial s : ℝ) := by exact_mod_cast hspec
    have hprod_ne : (∏ i : Fin (κ * L), (Nat.factorial (α i) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α i))
    rw [← hspecR, mul_assoc, mul_inv_cancel₀ hprod_ne, mul_one]
  have hnondeg_sum :
      (∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
          (IsNondegMultiIndex π),
        (∏ i : Fin (κ * L), (Nat.factorial (α i) : ℝ))⁻¹) =
      ((κ : ℝ) ^ s * (Nat.descFactorial L s : ℝ)) / (Nat.factorial s : ℝ) := by
    have h1 : ∀ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
        (IsNondegMultiIndex π),
        (∏ i : Fin (κ * L), (Nat.factorial (α i) : ℝ))⁻¹ = 1 := by
      intro α hα
      have hle1 : ∀ i, α i ≤ 1 := (Finset.mem_filter.mp hα).2.1
      have hprod1 : (∏ i : Fin (κ * L), (Nat.factorial (α i) : ℝ)) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        have := hle1 i
        interval_cases (α i) <;> simp
      rw [hprod1, inv_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcnt := card_nondegMultiIndex_mul_factorial π (s := s)
    have hcntR :
        (((Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
            (IsNondegMultiIndex π)).card : ℝ) * (Nat.factorial s : ℝ) =
          (Nat.descFactorial L s : ℝ) * (κ : ℝ) ^ s := by exact_mod_cast hcnt
    have hsne : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    apply mul_right_cancel₀ hsne
    rw [div_mul_cancel₀ _ hsne, hcntR, mul_comm]
  have hdeg_sum :
      (∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
          (fun α => ¬ IsNondegMultiIndex π α),
        (∏ i : Fin (κ * L), (Nat.factorial (α i) : ℝ))⁻¹) =
      ((κ : ℝ) ^ s / (Nat.factorial s : ℝ)) * ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) := by
    have hpart := Finset.sum_filter_add_sum_filter_not
      (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s)
      (IsNondegMultiIndex π)
      (fun α => (∏ i : Fin (κ * L), (Nat.factorial (α i) : ℝ))⁻¹)
    rw [hall_sum, hnondeg_sum] at hpart
    have : (∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
          (fun α => ¬ IsNondegMultiIndex π α),
        (∏ i : Fin (κ * L), (Nat.factorial (α i) : ℝ))⁻¹) =
        ((κ * L : ℝ) ^ s) / (Nat.factorial s : ℝ) -
          ((κ : ℝ) ^ s * (Nat.descFactorial L s : ℝ)) / (Nat.factorial s : ℝ) := by linarith
    rw [this, mul_pow]
    ring
  calc
    ‖∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
        (fun α => ¬ IsNondegMultiIndex π α), stageTermOfMultiIndex q π σ H lam α‖
        ≤ ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
            (fun α => ¬ IsNondegMultiIndex π α), ‖stageTermOfMultiIndex q π σ H lam α‖ :=
          norm_sum_le _ _
    _ ≤ ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
            (fun α => ¬ IsNondegMultiIndex π α),
          (maxOpNorm H * ‖lam‖) ^ s * (∏ i : Fin (κ * L), (Nat.factorial (α i) : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun α hα => ?_
          rw [← div_eq_mul_inv]
          exact norm_stageTermOfMultiIndex_le hq π σ H lam (Finset.mem_filter.mp hα).1
    _ = (maxOpNorm H * ‖lam‖) ^ s *
          ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (κ * L))) s).filter
            (fun α => ¬ IsNondegMultiIndex π α),
            (∏ i : Fin (κ * L), (Nat.factorial (α i) : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ = (maxOpNorm H * ‖lam‖) ^ s *
          (((κ : ℝ) ^ s / (Nat.factorial s : ℝ)) *
            ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ))) := by rw [hdeg_sum]
    _ = (((κ : ℝ) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
          ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) := by
          rw [mul_pow, mul_pow, mul_pow]; ring

/-- **Lemma 4, part 2 (`lem:degbound`, `eq:degavg`)**:
if `|q_a| ≤ 1` for all `a`, then the spectral norm of the `s`th-order degenerate term of the
average evolution `eq:avg` is at most `(κ Λ |λ|)^s / s! * (L^s - L(L-1)⋯(L-s+1))`. -/
theorem avgDegTerm_norm_le {κ L : ℕ} {q : Fin κ → ℝ} (hq : ∀ a : Fin κ, |q a| ≤ 1)
    (π : Fin κ → Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    ‖avgDegTerm q π H lam s‖ ≤
      (((κ : ℝ) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
        ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) := by
  rw [avgDegTerm_eq]
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  have hLpos : (0 : ℝ) < (Nat.factorial L : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos L)
  calc
    (Nat.factorial L : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin L), stageDegTerm q π σ H lam s‖
        ≤ (Nat.factorial L : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin L), ‖stageDegTerm q π σ H lam s‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hLpos.le)
    _ ≤ (Nat.factorial L : ℝ)⁻¹ *
          ∑ _σ : Equiv.Perm (Fin L),
            (((κ : ℝ) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
              ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun σ _ => stageDegTerm_norm_le hq π σ H lam s)
            (inv_nonneg.mpr hLpos.le)
    _ = (((κ : ℝ) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
          ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]

/-- Union bound on non-injective tuples (`eq` lines 513–518):
`L^s - L(L-1)⋯(L-s+1) ≤ (s choose 2) * L^(s-1)` for all `s : ℕ`. -/
theorem descFactorial_sub_le_choose_two (L s : ℕ) :
    L ^ s - Nat.descFactorial L s ≤ s.choose 2 * L ^ (s - 1) := by
  classical
  have hcard :
      L ^ s - Nat.descFactorial L s =
        ((Finset.univ : Finset (Fin s → Fin L)).filter (fun m => ¬ Function.Injective m)).card := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s → Fin L))) Function.Injective
    have hinj :
        ((Finset.univ : Finset (Fin s → Fin L)).filter Function.Injective).card =
          Nat.descFactorial L s := by
      have hbij :
          ((Finset.univ : Finset (Fin s → Fin L)).filter Function.Injective).card =
            Fintype.card (Fin s ↪ Fin L) := by
        rw [← Finset.card_univ]
        symm
        refine Finset.card_bij (fun m _ => (m : Fin s → Fin L)) ?_ ?_ ?_
        · intro m _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.injective⟩
        · intro m₁ _ m₂ _ h; exact DFunLike.coe_injective h
        · intro m hm; exact ⟨⟨m, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩
      rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    have hall : (Finset.univ : Finset (Fin s → Fin L)).card = L ^ s := by simp
    omega
  rw [hcard]
  let pairs : Finset (Fin s × Fin s) := Finset.univ.filter fun p => p.1 < p.2
  have hsub :
      ((Finset.univ : Finset (Fin s → Fin L)).filter (fun m => ¬ Function.Injective m)) ⊆
        pairs.biUnion fun p => Finset.univ.filter fun m : Fin s → Fin L => m p.1 = m p.2 := by
    intro m hm
    have hninj : ¬ Function.Injective m := (Finset.mem_filter.mp hm).2
    unfold Function.Injective at hninj
    push Not at hninj
    rcases hninj with ⟨i, j, hij, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩⟩
  have hfib_card : ∀ p ∈ pairs,
      (Finset.univ.filter fun m : Fin s → Fin L => m p.1 = m p.2).card = L ^ (s - 1) := by
    intro p hp
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    have hbij :
        Fintype.card { m : Fin s → Fin L // m p.1 = m p.2 } =
          Fintype.card ({ k : Fin s // k ≠ p.2 } → Fin L) := by
      refine Fintype.card_congr
        { toFun := fun m k => m.1 k.1
          invFun := fun f =>
            ⟨fun k => if hk : k = p.2 then f ⟨p.1, hne⟩ else f ⟨k, hk⟩, by
              simp [hne]⟩
          left_inv := fun m => by
            apply Subtype.ext
            funext k
            by_cases hk : k = p.2
            · subst hk; simp [m.2]
            · simp [hk]
          right_inv := fun f => by
            funext ⟨k, hk⟩
            simp [hk] }
    rw [← Fintype.card_subtype, hbij, Fintype.card_fun, Fintype.card_fin]
    have hsubcard : Fintype.card { k : Fin s // k ≠ p.2 } = s - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hsubcard]
  have hpairs_card : pairs.card = s.choose 2 := by
    have h1 : pairs.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin s))).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin s))) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        exact Finset.card_pair (ne_of_lt hlt)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
        have hm₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin s)) := heq ▸ Finset.mem_insert_self _ _
        have hm₂ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin s)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
        rcases p₁ with ⟨a₁, b₁⟩
        rcases p₂ with ⟨a₂, b₂⟩
        simp only at h1 h2 hm₁ hm₂
        ext
        · rcases hm₁ with rfl | rfl
          · rfl
          · rcases hm₂ with rfl | rfl <;> omega
        · rcases hm₂ with rfl | rfl
          · rcases hm₁ with rfl | rfl <;> omega
          · rfl
      · intro S hS
        obtain ⟨hsubS, hcardS⟩ := Finset.mem_powersetCard.mp hS
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcardS
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc
    ((Finset.univ : Finset (Fin s → Fin L)).filter (fun m => ¬ Function.Injective m)).card
        ≤ (pairs.biUnion fun p => Finset.univ.filter fun m : Fin s → Fin L => m p.1 = m p.2).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ p ∈ pairs, (Finset.univ.filter fun m : Fin s → Fin L => m p.1 = m p.2).card :=
          Finset.card_biUnion_le
    _ = ∑ _p ∈ pairs, L ^ (s - 1) := Finset.sum_congr rfl hfib_card
    _ = pairs.card * L ^ (s - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = s.choose 2 * L ^ (s - 1) := by rw [hpairs_card]

/-- Stronger intermediate fixed-order error bound (`eq:stronger` in the proof of Lemma 3):
the `s`th-order error of `V(λ) - (1/L!) ∑_σ S₂ₖ^σ(λ)` is `0` for `s ≤ 2k`, and at most
`2 (2 · 5^(k-1) Λ |λ|)^s / s! * (L^s - L.descFactorial s)` for `s > 2k` (which automatically
reduces to `2 (2 · 5^(k-1) Λ |λ|)^s / s! * L^s` when `s > L`). -/
theorem avg_suzuki_fixed_order_error_bound_stronger {L k : ℕ} (hk : 1 ≤ k)
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    ‖idealTaylorTerm H lam s -
        avgTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) H lam s‖ ≤
      if s ≤ 2 * k then 0
      else 2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
        ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) := by
  by_cases hs : s ≤ 2 * k
  · simp only [hs, ↓reduceIte]
    have havg :
        avgTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) H lam s =
          idealTaylorTerm H lam s := by
      rw [avgTaylorTerm_eq]
      have hterm : ∀ σ : Equiv.Perm (Fin L),
          stageTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam s =
            idealTaylorTerm H lam s := fun σ =>
        permutedSuzuki_taylorTerm_eq_ideal hk σ H lam hs
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)), one_smul]
    rw [havg, sub_self, norm_zero]
  · simp only [hs, ↓reduceIte]
    rw [idealTaylorTerm_eq_nondeg_add_deg, avgTaylorTerm_eq_nondeg_add_deg,
      randomized_product_formula_nondeg]
    have hcancel :
        (idealNondegTerm H lam s + idealDegTerm H lam s) -
          (idealNondegTerm H lam s +
            avgDegTerm (suzukiStageWeights k) (suzukiStagePerms k L) H lam s) =
          idealDegTerm H lam s -
            avgDegTerm (suzukiStageWeights k) (suzukiStagePerms k L) H lam s := by abel
    rw [hcancel]
    have h1 := idealDegTerm_norm_le H lam s
    have h2 := avgDegTerm_norm_le (abs_suzukiStageWeights_le_one k)
      (suzukiStagePerms k L) H lam s
    have hκ_ge1 : (1 : ℝ) ≤ (2 * (5 : ℝ) ^ (k - 1)) := by
      have : (1 : ℝ) ≤ (5 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
      linarith
    have hdesc_le : (Nat.descFactorial L s : ℝ) ≤ (L : ℝ) ^ s := by
      exact_mod_cast descFactorial_le_pow L s
    have h1' :
        ((maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
          ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) ≤
        ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
          ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) := by
      have hnn : 0 ≤ maxOpNorm H * ‖lam‖ := mul_nonneg (maxOpNorm_nonneg H) (norm_nonneg lam)
      have hbase : maxOpNorm H * ‖lam‖ ≤ 2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖ := by
        nlinarith
      have hdiff0 : 0 ≤ (L : ℝ) ^ s - (Nat.descFactorial L s : ℝ) := sub_nonneg.mpr hdesc_le
      gcongr
    have hcast : ((2 * 5 ^ (k - 1) : ℕ) : ℝ) = 2 * (5 : ℝ) ^ (k - 1) := by push_cast; ring
    rw [hcast] at h2
    have htri := norm_sub_le (idealDegTerm H lam s)
      (avgDegTerm (suzukiStageWeights k) (suzukiStagePerms k L) H lam s)
    linarith

/-- **Lemma 3 (`lem:bterm`, `eq:rand_fix`)** of Childs–Ostrander–Su (`arXiv:1805.08385`):
for `k ≥ 1`, matrices `{H_j}_{j=1}^L`, `λ ∈ ℂ`, and `s ∈ ℕ`, the `s`th-order spectral-norm error of
`V(λ) - (1/L!) ∑_σ S₂ₖ^σ(λ)` is `0` for `0 ≤ s ≤ 2k`, and at most
`((2 · 5^(k-1) Λ |λ|)^s / (s-2)!) * L^(s-1)` for `s > 2k`. -/
theorem avg_suzuki_fixed_order_error_bound {L k : ℕ} (hk : 1 ≤ k)
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    ‖idealTaylorTerm H lam s -
        avgTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) H lam s‖ ≤
      if s ≤ 2 * k then 0
      else ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial (s - 2) : ℝ)) *
        (L : ℝ) ^ (s - 1) := by
  have hstrong := avg_suzuki_fixed_order_error_bound_stronger hk H lam s
  by_cases hs : s ≤ 2 * k
  · simpa [hs] using hstrong
  · simp only [hs, ↓reduceIte] at hstrong ⊢
    have hs2 : 2 ≤ s := by omega
    have hfac : (Nat.factorial s : ℝ) = (s : ℝ) * ((s : ℝ) - 1) * (Nat.factorial (s - 2) : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs2
      simp only [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      ring
    have hcomb : 2 * ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) ≤
        (s : ℝ) * ((s : ℝ) - 1) * (L : ℝ) ^ (s - 1) := by
      have hle_nat := descFactorial_sub_le_choose_two L s
      have hdesc_le : Nat.descFactorial L s ≤ L ^ s := descFactorial_le_pow L s
      have h2choose : 2 * s.choose 2 = s * (s - 1) := by
        have := Nat.choose_two_right s
        have hdvd : 2 ∣ s * (s - 1) := Nat.even_mul_pred_self s |>.two_dvd
        omega
      have hnat2 : 2 * (L ^ s - Nat.descFactorial L s) ≤ s * (s - 1) * L ^ (s - 1) := by
        calc
          2 * (L ^ s - Nat.descFactorial L s)
              ≤ 2 * (s.choose 2 * L ^ (s - 1)) := Nat.mul_le_mul_left 2 hle_nat
          _ = (2 * s.choose 2) * L ^ (s - 1) := (mul_assoc _ _ _).symm
          _ = s * (s - 1) * L ^ (s - 1) := by rw [h2choose]
      have hR : (2 : ℝ) * ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) ≤
          (s : ℝ) * ((s : ℝ) - 1) * (L : ℝ) ^ (s - 1) := by
        have hcast := (Nat.cast_le (α := ℝ)).mpr hnat2
        rw [Nat.cast_mul, Nat.cast_sub hdesc_le, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_pow] at hcast
        simpa using hcast
      exact hR
    have hcoeff_nn :
        0 ≤ (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ) := by
      have := maxOpNorm_nonneg H
      positivity
    have hfac_ne : (Nat.factorial (s - 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - 2))
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs1_ne : ((s : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      linarith
    calc
      ‖idealTaylorTerm H lam s -
          avgTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) H lam s‖
          ≤ 2 * ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
              ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ)) := hstrong
      _ = ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
            (2 * ((L : ℝ) ^ s - (Nat.descFactorial L s : ℝ))) := by ring
      _ ≤ ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial s : ℝ)) *
            ((s : ℝ) * ((s : ℝ) - 1) * (L : ℝ) ^ (s - 1)) :=
            mul_le_mul_of_nonneg_left hcomb hcoeff_nn
      _ = ((2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖) ^ s / (Nat.factorial (s - 2) : ℝ)) *
            (L : ℝ) ^ (s - 1) := by
            rw [hfac]
            field_simp

/-- Individual permuted Suzuki fixed-order error bound (Eq. (586)–(591) in the proof of
Theorem 2): for `k ≥ 1` and any permutation `σ ∈ Sym(L)`, the `s`th-order error of
`V(λ) - S₂ₖ^σ(λ)` is `0` for `0 ≤ s ≤ 2k`, and at most
`2 (2 · 5^(k-1) Λ |λ| L)^s / s!` for `s > 2k`. -/
theorem stage_suzuki_fixed_order_error_bound {L k : ℕ} (hk : 1 ≤ k)
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    ‖idealTaylorTerm H lam s -
        stageTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam s‖ ≤
      if s ≤ 2 * k then 0
      else 2 * (2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖ * (L : ℝ)) ^ s /
        (Nat.factorial s : ℝ) := by
  by_cases hs : s ≤ 2 * k
  · simp only [hs, ↓reduceIte]
    rw [permutedSuzuki_taylorTerm_eq_ideal hk σ H lam hs, sub_self, norm_zero]
  · simp only [hs, ↓reduceIte]
    set C : ℝ := 2 * (5 : ℝ) ^ (k - 1) * maxOpNorm H * ‖lam‖ * (L : ℝ)
    have hC0 : 0 ≤ C := by
      have := maxOpNorm_nonneg H
      positivity
    have hκ_ge1 : (1 : ℝ) ≤ 2 * (5 : ℝ) ^ (k - 1) := by
      have : (1 : ℝ) ≤ (5 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
      linarith
    have hV : ‖idealTaylorTerm H lam s‖ ≤ C ^ s / (Nat.factorial s : ℝ) := by
      rw [idealTaylorTerm_eq]
      rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hHsum : ‖lam • ∑ j : Fin L, H j‖ ≤ C := by
        rw [norm_smul]
        have hsum := norm_sum_le_maxOpNorm_mul H
        have hnn : 0 ≤ maxOpNorm H * ‖lam‖ * (L : ℝ) := by
          have := maxOpNorm_nonneg H; positivity
        calc
          ‖lam‖ * ‖∑ j : Fin L, H j‖ ≤ ‖lam‖ * (maxOpNorm H * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
          _ = 1 * (maxOpNorm H * ‖lam‖ * (L : ℝ)) := by ring
          _ ≤ (2 * (5 : ℝ) ^ (k - 1)) * (maxOpNorm H * ‖lam‖ * (L : ℝ)) :=
            mul_le_mul_of_nonneg_right hκ_ge1 hnn
          _ = C := by simp only [C]; ring
      cases s with
      | zero => simpa using (Matrix.l2_opNorm_one_le (n := d) (𝕜 := ℂ))
      | succ s =>
        exact (norm_pow_le' _ (Nat.succ_pos s)).trans (pow_le_pow_left₀ (norm_nonneg _) hHsum _)
    have hS : ‖stageTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam s‖ ≤
        C ^ s / (Nat.factorial s : ℝ) := by
      rw [stageTaylorTerm_eq]
      refine (norm_taylorTermList_le _ s).trans ?_
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hsum_le :
          ((stageFactors (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam).map
            fun A => ‖A‖).sum ≤ C := by
        rw [stageFactors_eq]
        rw [List.map_map, ← Fin.sum_univ_def]
        calc
          (∑ i : Fin (2 * 5 ^ (k - 1) * L),
              ‖((suzukiStageWeights k (finProdFinEquiv.symm i).1 : ℂ) * lam) •
                H (σ (suzukiStagePerms k L (finProdFinEquiv.symm i).1
                  (finProdFinEquiv.symm i).2))‖)
              ≤ ∑ _i : Fin (2 * 5 ^ (k - 1) * L), maxOpNorm H * ‖lam‖ := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have h1 := abs_suzukiStageWeights_le_one k (finProdFinEquiv.symm i).1
                have h2 := norm_le_maxOpNorm H
                  (σ (suzukiStagePerms k L (finProdFinEquiv.symm i).1
                    (finProdFinEquiv.symm i).2))
                calc
                  |suzukiStageWeights k (finProdFinEquiv.symm i).1| * ‖lam‖ *
                      ‖H (σ (suzukiStagePerms k L (finProdFinEquiv.symm i).1
                        (finProdFinEquiv.symm i).2))‖
                      ≤ 1 * ‖lam‖ * maxOpNorm H := by gcongr
                  _ = maxOpNorm H * ‖lam‖ := by ring
          _ = C := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                simp only [C]
                push_cast
                ring
      exact pow_le_pow_left₀
        (List.sum_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨B, _, rfl⟩; exact norm_nonneg B)
        hsum_le s
    calc
      ‖idealTaylorTerm H lam s -
          stageTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam s‖
          ≤ ‖idealTaylorTerm H lam s‖ +
              ‖stageTaylorTerm (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam s‖ :=
            norm_sub_le _ _
      _ ≤ C ^ s / (Nat.factorial s : ℝ) + C ^ s / (Nat.factorial s : ℝ) := add_le_add hV hS
      _ = 2 * C ^ s / (Nat.factorial s : ℝ) := by ring

end ErrorBounds

end Papers.arxiv_1805_08385
