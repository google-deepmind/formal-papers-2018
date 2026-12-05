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

public import Papers.arxiv_1811_01248.CompressionBoostingBlocks
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compression-Boosting Entropy Inequalities and Decay Bounds (Lemma 6)

This module proves the `k = 0` and general `k`-order fixed-block binomial entropy bounds
(`main.tex:226-238`) via Lemma 5 (`lemma_fixed_length`) and Belazzougui context convexity
(`trieContext_convex`), together with the elementary `m^γ · (log₂ m)² = o(m)` decay bound for
Lemma 6 (`lemma:compression_boosting`, `main.tex:219-241`) of Dmitry Kosolobov and Nikita
Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main results

* `Papers.arxiv_1811_01248.cb_sum_logb_choose_zero`: `k = 0` binomial sum upper bound
  `∑_{c,i} log₂ C(b_i, n_{c,i}) ≤ m · H₀(T(D)) + m · log₂ e + log₂ e`.
* `Papers.arxiv_1811_01248.cb_sum_logb_choose_pos`: general `k`-order boosting bound
  `∑_{c,i} log₂ C(b_i, n_{c,i}) ≤ m · H_k(T(D)) + m · log₂ e + log₂ e + 2 · σ^(k+1) · b`.
* `Papers.arxiv_1811_01248.rpow_mul_log_sq_le_eps`: `m^γ · (⌊log₂(m + 1)⌋ + 1)² = o(m)` for
  every `γ < 1`.
* `Papers.arxiv_1811_01248.cb_two_le_m_and_sigma_le_m`: `2 ≤ σ ≤ m^δ` (`δ < 1`) implies
  `2 ≤ m` and `σ ≤ m`.
-/

public section

namespace Papers.arxiv_1811_01248

open Finset

/-! ## `k = 0` binomial sum bound (`main.tex:226`) -/

/-- `k = 0` binomial sum bound (`main.tex:226`):
`∑_{c, i} log₂ C(b_i, n_{c,i}) ≤ m · H₀(T(D)) + m · log₂ e + log₂ e`. -/
theorem cb_sum_logb_choose_zero {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    ∑ c : Fin σ, ∑ i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ),
        Real.logb 2
          (Nat.choose (cbBlkLen (trieEdgeCount D) σ i.val) (cbCount D hσ c i) : ℝ) ≤
      trieEntropyCost D 0 + (trieEdgeCount D : ℝ) * Real.logb 2 (Real.exp 1) +
        Real.logb 2 (Real.exp 1) := by
  set m := trieEdgeCount D
  set t := cbNumBlocksPerChar m σ
  have hstep1 : ∑ c : Fin σ, ∑ i : Fin t,
        Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ c i) : ℝ) ≤
      ∑ c : Fin σ, Real.logb 2 (Nat.choose (m + 1) (popcount (bitArrayChar D c)) : ℝ) := by
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 := sum_logb_two_choose_le Finset.univ (fun i : Fin t => cbBlkLen m σ i.val)
      (fun i : Fin t => cbCount D hσ c i) (fun i _ => cbCount_le_blkLen D hσ c i)
    rwa [sum_cbBlkLen hσ, sum_cbCount_per_char D hσ c] at h1
  have hstep2 : ∑ c : Fin σ, Real.logb 2 (Nat.choose (m + 1) (popcount (bitArrayChar D c)) : ℝ) ≤
      ∑ c : Fin σ, (entropyTerm (m + 1) (popcount (bitArrayChar D c)) +
        (popcount (bitArrayChar D c) : ℝ) * Real.logb 2 (Real.exp 1)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases h0 : popcount (bitArrayChar D c) = 0
    · simp [h0, entropyTerm_zero_right]
    · have hpos : 0 < popcount (bitArrayChar D c) := Nat.pos_of_ne_zero h0
      have hle : popcount (bitArrayChar D c) ≤ m + 1 := by
        rw [popcount_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      rw [entropyTerm_eq_of_pos hpos]
      exact logb_two_choose_le hpos hle
  have hsum_pop : ∑ c : Fin σ, (popcount (bitArrayChar D c) : ℝ) = (m : ℝ) := by
    have h1 : ∑ c : Fin σ, popcount (bitArrayChar D c) = m := by
      simp_rw [popcount_eq_card_filter]; exact sum_card_bitArrayChar_eq_trieEdgeCount D
    exact_mod_cast h1
  have hstep3 : ∑ c : Fin σ, entropyTerm (m + 1) (popcount (bitArrayChar D c)) ≤
      trieEntropyCost D 0 + Real.logb 2 (Real.exp 1) := by
    have href := refined_hon_boosting_bound D 0
    dsimp only at href
    have huniv0 : (Finset.univ : Finset (Fin 0 → Option (Fin σ))) = {Fin.elim0} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim w Fin.elim0
    rw [huniv0, Finset.sum_singleton] at href
    have hm0 : (Finset.univ.filter fun i : Fin (trieEdgeCount D + 1) =>
        trieContext 0 (istr D i) = Fin.elim0).card = m + 1 := by
      have hall : ∀ i : Fin (trieEdgeCount D + 1), trieContext 0 (istr D i) = Fin.elim0 :=
        fun _ => Subsingleton.elim _ _
      simp [hall, m]
    have hcnt0 : ∀ c : Fin σ, (trieContextString D 0 Fin.elim0).count c =
        popcount (bitArrayChar D c) := fun c => by
      rw [count_trieContextString, popcount_eq_card_filter]
      apply congrArg Finset.card; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_iff_right (Subsingleton.elim _ _)
    have hhref : ∑ c : Fin σ, entropyTerm (m + 1) (popcount (bitArrayChar D c)) ≤
        trieEntropyCost D 0 + Real.logb 2 (Real.exp 1) := by
      simpa only [hm0, hcnt0] using href
    exact hhref
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_pop] at hstep2
  linarith

/-! ## Contiguous context-run grouping and general `k`-order boosting bound (`main.tex:228-236`) -/

private theorem list_flatMap_flatten {α β : Type*} (L : List (List α)) (f : α → List β) :
    L.flatten.flatMap f = (L.map fun r => r.flatMap f).flatten := by
  induction L with
  | nil => rfl
  | cons r L ih => simp [ih]

private theorem list_map_attach {α β : Type*} (l : List α) (f : α → β) :
    l.attach.map (fun x => f x.val) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg (f a :: ·) ih

/-- Contiguous run grouping of a list by a key function `key : α → β`. -/
private def groupRuns {α β : Type*} [DecidableEq β] (key : α → β) : List α → List (List α)
  | [] => []
  | a :: xs =>
    match groupRuns key xs with
    | [] => [[a]]
    | r :: rs =>
      match r with
      | [] => [a] :: rs
      | b :: bs => if key a = key b then (a :: b :: bs) :: rs else [a] :: (b :: bs) :: rs

private theorem groupRuns_flatten {α β : Type*} [DecidableEq β] (key : α → β) (l : List α) :
    (groupRuns key l).flatten = l := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [groupRuns]
    cases h : groupRuns key xs with
    | nil =>
      rw [h] at ih; simp only [List.flatten_nil] at ih; subst ih; rfl
    | cons r rs =>
      rw [h] at ih
      cases r with
      | nil =>
        simp only [List.flatten_cons, List.nil_append] at ih
        simp only [List.flatten_cons, List.singleton_append]
        exact congrArg (a :: ·) ih
      | cons b bs =>
        by_cases hab : key a = key b
        · simp only [hab, ↓reduceIte, List.flatten_cons, List.cons_append] at ih ⊢
          exact congrArg (a :: ·) ih
        · simp only [hab, ↓reduceIte, List.flatten_cons, List.singleton_append] at ih ⊢
          exact congrArg (a :: ·) ih

private theorem groupRuns_mem_nonempty {α β : Type*} [DecidableEq β] (key : α → β) (l : List α) :
    ∀ r ∈ groupRuns key l, r ≠ [] := by
  induction l with
  | nil => intro r hr; simp [groupRuns] at hr
  | cons a xs ih =>
    simp only [groupRuns]
    cases h : groupRuns key xs with
    | nil =>
      intro r hr; simp only [List.mem_singleton] at hr; rw [hr]; exact List.cons_ne_nil _ _
    | cons r₀ rs =>
      have hr₀_ne : r₀ ≠ [] := ih r₀ (by rw [h]; exact List.mem_cons_self)
      cases r₀ with
      | nil => exact absurd rfl hr₀_ne
      | cons b bs =>
        intro r hr
        by_cases hab : key a = key b
        · dsimp only at hr; simp only [hab, ↓reduceIte] at hr
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact List.cons_ne_nil _ _
          · exact ih r (by rw [h]; exact List.mem_cons_of_mem _ hmem)
        · dsimp only at hr; simp only [hab, ↓reduceIte] at hr
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact List.cons_ne_nil _ _
          · exact ih r (by rw [h]; exact hmem)

private theorem groupRuns_const_key {α β : Type*} [DecidableEq β] (key : α → β) (l : List α) :
    ∀ r ∈ groupRuns key l, ∀ x ∈ r, ∀ y ∈ r, key x = key y := by
  induction l with
  | nil => intro r hr; simp [groupRuns] at hr
  | cons a xs ih =>
    simp only [groupRuns]
    cases h : groupRuns key xs with
    | nil =>
      intro r hr x hx y hy; simp only [List.mem_singleton] at hr; subst hr
      simp only [List.mem_singleton] at hx hy; rw [hx, hy]
    | cons r₀ rs =>
      have hr₀_ne : r₀ ≠ [] :=
        groupRuns_mem_nonempty key xs r₀ (by rw [h]; exact List.mem_cons_self)
      cases r₀ with
      | nil => exact absurd rfl hr₀_ne
      | cons b bs =>
        intro r hr x hx y hy
        by_cases hab : key a = key b
        · dsimp only at hr; simp only [hab, ↓reduceIte] at hr
          rcases List.mem_cons.mp hr with rfl | hmem
          · have hbase := ih (b :: bs) (by rw [h]; exact List.mem_cons_self)
            rcases List.mem_cons.mp hx with rfl | hx' <;>
              rcases List.mem_cons.mp hy with rfl | hy'
            · rfl
            · exact hab.trans (hbase b List.mem_cons_self y hy')
            · exact (hbase x hx' b List.mem_cons_self).trans hab.symm
            · exact hbase x hx' y hy'
          · exact ih r (by rw [h]; exact List.mem_cons_of_mem _ hmem) x hx y hy
        · dsimp only at hr; simp only [hab, ↓reduceIte] at hr
          rcases List.mem_cons.mp hr with rfl | hmem
          · simp only [List.mem_singleton] at hx hy; rw [hx, hy]
          · exact ih r (by rw [h]; exact hmem) x hx y hy

private theorem groupRuns_adj_ne {α β : Type*} [DecidableEq β] (key : α → β) (l : List α) :
    ∀ (i : ℕ) (h1 : i + 1 < (groupRuns key l).length),
      ∀ x ∈ (groupRuns key l)[i]'(by omega),
      ∀ y ∈ (groupRuns key l)[i + 1]'h1, key x ≠ key y := by
  induction l with
  | nil => intro i h1; simp [groupRuns] at h1
  | cons a xs ih =>
    have hconst := groupRuns_const_key key xs
    cases h : groupRuns key xs with
    | nil =>
      intro i h1; simp [groupRuns, h] at h1
    | cons r₀ rs =>
      have hr₀_ne : r₀ ≠ [] :=
        groupRuns_mem_nonempty key xs r₀ (by rw [h]; exact List.mem_cons_self)
      cases r₀ with
      | nil => exact absurd rfl hr₀_ne
      | cons b bs =>
        by_cases hab : key a = key b
        · have heq : groupRuns key (a :: xs) = (a :: b :: bs) :: rs := by
            simp [groupRuns, h, hab]
          intro i h1 x hx y hy
          have h1' : i + 1 < ((a :: b :: bs) :: rs).length := by rwa [heq] at h1
          have hx' : x ∈ ((a :: b :: bs) :: rs)[i]'(by omega) := by simpa [heq] using hx
          have hy' : y ∈ ((a :: b :: bs) :: rs)[i + 1]'h1' := by simpa [heq] using hy
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero] at hx'
            have h0 := ih 0 (by rw [h]; simpa using h1')
            have hxb : key x = key b := by
              rcases List.mem_cons.mp hx' with rfl | hx''
              · exact hab
              · exact hconst (b :: bs) (by rw [h]; exact List.mem_cons_self) x hx'' b
                  List.mem_cons_self
            rw [hxb]
            exact h0 b (by simp [h]) y (by simpa [h] using hy')
          | succ j =>
            have hj := ih (j + 1) (by rw [h]; simpa using h1')
            exact hj x (by simpa [h] using hx') y (by simpa [h] using hy')
        · have heq : groupRuns key (a :: xs) = [a] :: (b :: bs) :: rs := by
            simp [groupRuns, h, hab]
          intro i h1 x hx y hy
          have h1' : i + 1 < ([a] :: (b :: bs) :: rs).length := by rwa [heq] at h1
          have hx' : x ∈ ([a] :: (b :: bs) :: rs)[i]'(by omega) := by simpa [heq] using hx
          have hy' : y ∈ ([a] :: (b :: bs) :: rs)[i + 1]'h1' := by simpa [heq] using hy
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.mem_singleton] at hx'
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hy'
            subst hx'
            have hyb : key y = key b :=
              hconst (b :: bs) (by rw [h]; exact List.mem_cons_self) y hy' b List.mem_cons_self
            rw [hyb]; exact hab
          | succ j =>
            have hj := ih j (by rw [h]; simpa using h1')
            exact hj x (by simpa [h] using hx') y (by simpa [h] using hy')

/-- General `k`-order compression-boosting binomial sum bound (`main.tex:228-236`):
for EVERY `k : ℕ` and `2 ≤ σ`,
`∑_{c,i} log₂ C(b_i, n_{c,i}) ≤ m · H_k(T(D)) + m · log₂ e + log₂ e + 2 · σ^(k+1) · b`. -/
theorem cb_sum_logb_choose_pos {σ : ℕ} (D : List (List (Fin σ))) (hσ : 2 ≤ σ) (k : ℕ) :
    ∑ c : Fin σ, ∑ i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ),
        Real.logb 2
          (Nat.choose (cbBlkLen (trieEdgeCount D) σ i.val) (cbCount D (by omega) c i) : ℝ) ≤
      trieEntropyCost D k + (trieEdgeCount D : ℝ) * Real.logb 2 (Real.exp 1) +
        Real.logb 2 (Real.exp 1) +
        2 * ((σ : ℝ) ^ (k + 1)) * (cbBlockSize (trieEdgeCount D) σ : ℝ) := by
  have hσ_pos : 0 < σ := by omega
  set m := trieEdgeCount D
  set b := cbBlockSize m σ
  set t := cbNumBlocksPerChar m σ
  have hb : 0 < b := cbBlockSize_pos hσ_pos
  -- Step 1: `log₂ C(b_i, n_{c,i}) ≤ entropyTerm b_i n_{c,i} + n_{c,i} * log₂ e`
  have hstep1 : ∑ c : Fin σ, ∑ i : Fin t,
        Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ) ≤
      (∑ i : Fin t, ∑ c : Fin σ, entropyTerm (cbBlkLen m σ i.val) (cbCount D hσ_pos c i)) +
        (m : ℝ) * Real.logb 2 (Real.exp 1) := by
    have hper : ∀ c : Fin σ, ∀ i : Fin t,
        Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ) ≤
          entropyTerm (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) +
            (cbCount D hσ_pos c i : ℝ) * Real.logb 2 (Real.exp 1) := fun c i => by
      by_cases h0 : cbCount D hσ_pos c i = 0
      · simp [h0, entropyTerm_zero_right]
      · have hpos := Nat.pos_of_ne_zero h0
        rw [entropyTerm_eq_of_pos hpos]
        exact logb_two_choose_le hpos (cbCount_le_blkLen D hσ_pos c i)
    have hsum : ∑ c : Fin σ, ∑ i : Fin t,
          Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ) ≤
        ∑ c : Fin σ, ∑ i : Fin t,
          (entropyTerm (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) +
            (cbCount D hσ_pos c i : ℝ) * Real.logb 2 (Real.exp 1)) :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => hper c i
    simp_rw [Finset.sum_add_distrib] at hsum
    have hcomm : (∑ c : Fin σ, ∑ i : Fin t,
          entropyTerm (cbBlkLen m σ i.val) (cbCount D hσ_pos c i)) =
        ∑ i : Fin t, ∑ c : Fin σ, entropyTerm (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) :=
      Finset.sum_comm
    have htot : ∑ c : Fin σ, ∑ i : Fin t,
        (cbCount D hσ_pos c i : ℝ) * Real.logb 2 (Real.exp 1) =
        (m : ℝ) * Real.logb 2 (Real.exp 1) := by
      simp_rw [← Finset.sum_mul]
      have hnat : ∑ c : Fin σ, ∑ i : Fin t, cbCount D hσ_pos c i = m := sum_cbCount_all D hσ_pos
      have hcast : (∑ c : Fin σ, ∑ i : Fin t, (cbCount D hσ_pos c i : ℝ)) = (m : ℝ) := by
        exact_mod_cast hnat
      rw [hcast]
    linarith
  -- Step 2 (`main.tex:231-232`): concavity bound
  let nBlk : Fin t → ℕ := fun i => ∑ c : Fin σ, cbCount D hσ_pos c i
  have hstep2 : ∑ i : Fin t, ∑ c : Fin σ, entropyTerm (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) ≤
      (∑ i : Fin t, ∑ c : Fin σ, entropyTerm (nBlk i) (cbCount D hσ_pos c i)) +
        Real.logb 2 (Real.exp 1) := by
    have hper_i : ∀ i : Fin t,
        ∑ c : Fin σ, entropyTerm (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) ≤
          (∑ c : Fin σ, entropyTerm (nBlk i) (cbCount D hσ_pos c i)) +
            ((cbBlkLen m σ i.val : ℝ) - (nBlk i : ℝ)) * Real.logb 2 (Real.exp 1) := fun i => by
      by_cases hn0 : nBlk i = 0
      · have hall0 : ∀ c : Fin σ, cbCount D hσ_pos c i = 0 := fun c =>
          Nat.eq_zero_of_le_zero (hn0 ▸ Finset.single_le_sum
            (f := fun c' : Fin σ => cbCount D hσ_pos c' i) (fun _ _ => Nat.zero_le _) (mem_univ c))
        simp only [hall0, entropyTerm_zero_right, Finset.sum_const_zero, hn0, Nat.cast_zero,
          sub_zero, zero_add]
        exact mul_nonneg (Nat.cast_nonneg _) logb_two_exp_one_pos.le
      · have hn_pos : (0 : ℝ) < (nBlk i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hb_pos : (0 : ℝ) < (cbBlkLen m σ i.val : ℝ) :=
          Nat.cast_pos.mpr (cbBlkLen_pos hσ_pos i.isLt)
        have hterm : ∀ c : Fin σ,
            entropyTerm (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) ≤
              entropyTerm (nBlk i) (cbCount D hσ_pos c i) +
                ((cbCount D hσ_pos c i : ℝ) / (nBlk i : ℝ)) *
                  ((cbBlkLen m σ i.val : ℝ) - (nBlk i : ℝ)) *
                  Real.logb 2 (Real.exp 1) := fun c => by
          by_cases hc0 : cbCount D hσ_pos c i = 0
          · simp [hc0, entropyTerm_zero_right]
          · have hc_pos : (0 : ℝ) < (cbCount D hσ_pos c i : ℝ) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
            rw [entropyTerm_eq_of_pos (Nat.pos_of_ne_zero hc0),
              entropyTerm_eq_of_pos (Nat.pos_of_ne_zero hc0)]
            have hx : 0 < (nBlk i : ℝ) / (cbCount D hσ_pos c i : ℝ) := div_pos hn_pos hc_pos
            have hxd : (nBlk i : ℝ) / (cbCount D hσ_pos c i : ℝ) +
                ((cbBlkLen m σ i.val : ℝ) - (nBlk i : ℝ)) / (cbCount D hσ_pos c i : ℝ) =
                (cbBlkLen m σ i.val : ℝ) / (cbCount D hσ_pos c i : ℝ) := by
              rw [← add_div]; ring
            have hlog := logb_two_add_le hx (by rw [hxd]; exact div_pos hb_pos hc_pos)
            rw [hxd] at hlog
            have hmul := mul_le_mul_of_nonneg_left hlog hc_pos.le
            have hsimp : (cbCount D hσ_pos c i : ℝ) *
                (((cbBlkLen m σ i.val : ℝ) - (nBlk i : ℝ)) / (cbCount D hσ_pos c i : ℝ) *
                  Real.logb 2 (Real.exp 1) /
                  ((nBlk i : ℝ) / (cbCount D hσ_pos c i : ℝ))) =
                (cbCount D hσ_pos c i : ℝ) / (nBlk i : ℝ) *
                  ((cbBlkLen m σ i.val : ℝ) - (nBlk i : ℝ)) * Real.logb 2 (Real.exp 1) := by
              field_simp [hc_pos.ne', hn_pos.ne']
            linarith
        have hsum_c : ∑ c : Fin σ, entropyTerm (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) ≤
            ∑ c : Fin σ, (entropyTerm (nBlk i) (cbCount D hσ_pos c i) +
              ((cbCount D hσ_pos c i : ℝ) / (nBlk i : ℝ)) *
                ((cbBlkLen m σ i.val : ℝ) - (nBlk i : ℝ)) * Real.logb 2 (Real.exp 1)) :=
          Finset.sum_le_sum fun c _ => hterm c
        rw [Finset.sum_add_distrib] at hsum_c
        have hsum_coeff : ∑ c : Fin σ,
            ((cbCount D hσ_pos c i : ℝ) / (nBlk i : ℝ)) *
              ((cbBlkLen m σ i.val : ℝ) - (nBlk i : ℝ)) * Real.logb 2 (Real.exp 1) =
            ((cbBlkLen m σ i.val : ℝ) - (nBlk i : ℝ)) * Real.logb 2 (Real.exp 1) := by
          simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.sum_mul]
          have hcast : ∑ c : Fin σ, (cbCount D hσ_pos c i : ℝ) = (nBlk i : ℝ) := by
            dsimp [nBlk]; push_cast; rfl
          rw [hcast, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
        linarith
    have hsum_i : ∑ i : Fin t, ∑ c : Fin σ,
          entropyTerm (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) ≤
        ∑ i : Fin t, ((∑ c : Fin σ, entropyTerm (nBlk i) (cbCount D hσ_pos c i)) +
          ((cbBlkLen m σ i.val : ℝ) - (nBlk i : ℝ)) * Real.logb 2 (Real.exp 1)) :=
      Finset.sum_le_sum fun i _ => hper_i i
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib] at hsum_i
    have hsb : ∑ i : Fin t, (cbBlkLen m σ i.val : ℝ) = (m : ℝ) + 1 := by
      have := sum_cbBlkLen (m := m) hσ_pos; exact_mod_cast this
    have hsn : ∑ i : Fin t, (nBlk i : ℝ) = (m : ℝ) := by
      have h1 : ∑ i : Fin t, nBlk i = m := by
        dsimp [nBlk]; rw [Finset.sum_comm]; exact sum_cbCount_all D hσ_pos
      exact_mod_cast h1
    rw [hsb, hsn] at hsum_i
    linarith
  -- Step 3 (`main.tex:234-236`): apply Lemma 5 (`lemma_fixed_length`) to block vs context runs
  let edgeAt : Fin (m + 1) → List (Fin σ) := fun u =>
    (List.finRange σ).filter fun c => bitArrayChar D c u
  let blockVerts : Fin t → List (Fin (m + 1)) := fun i =>
    (List.finRange (cbBlkLen m σ i.val)).map fun off =>
      ⟨i.val * b + off.val,
        lt_of_lt_of_le (Nat.add_lt_add_left off.isLt _) (cbBlkLen_add_mul_le hσ_pos i.isLt)⟩
  let ps' : List (List (Fin σ)) := (List.finRange t).map fun i => (blockVerts i).flatMap edgeAt
  let runs := groupRuns (fun u : Fin (m + 1) => trieContext k (istr D u)) (List.finRange (m + 1))
  let ps : List (List (Fin σ)) := runs.map fun r => r.flatMap edgeAt
  have hblk_flat : ((List.finRange t).map blockVerts).flatten = List.finRange (m + 1) := by
    apply List.ext_getElem
    · rw [List.length_flatten, List.map_map, List.length_finRange]
      have hsum : ((List.finRange t).map (List.length ∘ blockVerts)).sum =
          ∑ i : Fin t, cbBlkLen m σ i.val := by
        have haux : ∀ (l : List (Fin t)), l.Nodup →
            (l.map (List.length ∘ blockVerts)).sum = ∑ i ∈ l.toFinset, cbBlkLen m σ i.val := by
          intro l hnd; induction l with
          | nil => simp
          | cons a l ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.toFinset_cons]
            rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
            simp [blockVerts]
        have h := haux (List.finRange t) (List.nodup_finRange t)
        simpa [List.toFinset_finRange] using h
      rw [hsum, sum_cbBlkLen hσ_pos]
    · intro idx h1 h2
      rw [List.length_finRange] at h2
      rw [List.getElem_finRange]
      have hi_lt : idx / b < t := by
        rw [Nat.div_lt_iff_lt_mul hb]
        exact lt_of_lt_of_le h2 (le_numBlocks_mul_cbBlockSize hσ_pos)
      have hdm : idx / b * b + idx % b = idx := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod idx b
      have hoff_lt : idx % b < cbBlkLen m σ (idx / b) := by
        rw [cbBlkLen_eq]
        have hdm' : idx / b * cbBlockSize m σ + idx % b = idx := hdm
        exact lt_min (Nat.mod_lt idx hb) (by omega)
      have hpref_len : ((((List.finRange t).map blockVerts).take (idx / b)).map List.length).sum =
          idx / b * b := by
        rw [← List.map_take, List.map_map]
        have hgen : ∀ n, n ≤ idx / b →
            (((List.finRange t).take n).map (List.length ∘ blockVerts)).sum = n * b := by
          intro n hn; induction n with
          | zero => simp
          | succ n ih =>
            have hnt : n < (List.finRange t).length := by rw [List.length_finRange]; omega
            rw [List.take_succ_eq_append_getElem hnt, List.map_append, List.map_singleton,
              List.sum_append, List.sum_singleton, ih (by omega)]
            simp only [Function.comp_apply, List.getElem_finRange, blockVerts, List.length_map,
              List.length_finRange]
            rw [cbBlkLen_eq_blockSize hσ_pos (by change n + 1 < t; omega), Nat.add_mul, Nat.one_mul]
        exact hgen (idx / b) le_rfl
      have hlist_eq : ((List.finRange t).map blockVerts).flatten =
          (((List.finRange t).map blockVerts).take (idx / b)).flatten ++
          (blockVerts ⟨idx / b, hi_lt⟩ ++
            (((List.finRange t).map blockVerts).drop (idx / b + 1)).flatten) := by
        have hsp := List.take_append_drop (idx / b) ((List.finRange t).map blockVerts)
        have hdrop : ((List.finRange t).map blockVerts).drop (idx / b) =
            blockVerts ⟨idx / b, hi_lt⟩ ::
              ((List.finRange t).map blockVerts).drop (idx / b + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [hi_lt])]; simp
        conv_lhs => rw [← hsp, hdrop, List.flatten_append, List.flatten_cons]
      have hlen_pre : ((((List.finRange t).map blockVerts).take (idx / b)).flatten).length =
          idx / b * b := by rw [List.length_flatten, hpref_len]
      have hlen_bv : (blockVerts ⟨idx / b, hi_lt⟩).length = cbBlkLen m σ (idx / b) := by
        simp [blockVerts]
      simp only [hlist_eq]
      rw [List.getElem_append_right (by omega),
        List.getElem_append_left (by rw [hlen_pre, hlen_bv]; omega)]
      have hbv_get : (blockVerts ⟨idx / b, hi_lt⟩)[idx -
            ((((List.finRange t).map blockVerts).take (idx / b)).flatten).length]'(by
              rw [hlen_pre, hlen_bv]; omega) =
          (blockVerts ⟨idx / b, hi_lt⟩)[idx % b]'(by rw [hlen_bv]; exact hoff_lt) := by
        congr 1; omega
      rw [hbv_get]
      simp only [blockVerts, List.getElem_map, List.getElem_finRange]
      apply Fin.ext
      simp only [Fin.val_cast]
      exact hdm
  have hflat_eq : ps.flatten = ps'.flatten := by
    dsimp only [ps, ps']
    have hps'_map : ((List.finRange t).map fun i => (blockVerts i).flatMap edgeAt) =
        ((List.finRange t).map blockVerts).map fun r => r.flatMap edgeAt := by
      rw [List.map_map]; rfl
    rw [hps'_map, ← list_flatMap_flatten, ← list_flatMap_flatten, groupRuns_flatten, hblk_flat]
  have hcount_edge : ∀ (u : Fin (m + 1)) (c : Fin σ),
      (edgeAt u).count c = if bitArrayChar D c u = true then 1 else 0 := fun u c => by
    dsimp only [edgeAt]
    cases hca : bitArrayChar D c u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.count_eq_zero.mpr fun hm => by
        have := (List.mem_filter.mp hm).2; rw [hca] at this; exact Bool.false_ne_true this
    · simp only [↓reduceIte]
      rw [List.count_filter (p := fun c' => bitArrayChar D c' u) hca, List.count_finRange]
  have hcount_flatMap : ∀ (l : List (Fin (m + 1))), l.Nodup → ∀ c : Fin σ,
      (l.flatMap edgeAt).count c =
        (l.toFinset.filter fun u => bitArrayChar D c u = true).card := by
    intro l hnd c; induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.count_append, List.toFinset_cons]
      rw [ih hnd.2, hcount_edge a c, Finset.filter_insert]
      have hnot : a ∉ l.toFinset := by simpa using hnd.1
      cases hca : bitArrayChar D c a
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      · simp only [↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter, hnot])]; omega
  have hcount_block : ∀ i : Fin t, ∀ c : Fin σ,
      ((blockVerts i).flatMap edgeAt).count c = cbCount D hσ_pos c i := by
    intro i c
    rw [cbCount_eq, popcount_eq_card_filter]
    have hnd_b : (blockVerts i).Nodup := by
      refine (List.nodup_finRange _).map fun o₁ o₂ heq => ?_
      have hval := congrArg Fin.val heq; exact Fin.ext (by dsimp at hval; omega)
    rw [hcount_flatMap (blockVerts i) hnd_b c]
    refine (Finset.card_bij
      (fun (o : Fin (cbBlkLen m σ i.val)) _ =>
        (⟨i.val * b + o.val, lt_of_lt_of_le (Nat.add_lt_add_left o.isLt _)
          (cbBlkLen_add_mul_le hσ_pos i.isLt)⟩ : Fin (m + 1))) ?_ ?_ ?_).symm
    · intro o ho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, blockVerts,
        List.mem_map, List.mem_finRange, cbBlockFn_apply] at ho ⊢
      exact ⟨⟨o, rfl⟩, ho⟩
    · intro o₁ _ o₂ _ heq
      have hval := congrArg Fin.val heq; dsimp only at hval; exact Fin.ext (by omega)
    · intro u hu
      simp only [Finset.mem_filter, List.mem_toFinset, blockVerts, List.mem_map,
        List.mem_finRange, true_and] at hu
      rcases hu with ⟨⟨o, rfl⟩, hbt⟩
      refine ⟨o, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cbBlockFn_apply]
      exact hbt
  have hlen_block : ∀ i : Fin t, ((blockVerts i).flatMap edgeAt).length = nBlk i := fun i => by
    rw [← sum_count_eq_length]
    exact Finset.sum_congr rfl fun c _ => hcount_block i c
  have hps'_le : ∀ s' ∈ ps', s'.length ≤ σ * b := by
    intro s' hs'
    rcases List.mem_map.mp hs' with ⟨i, _, rfl⟩
    rw [hlen_block i]
    calc nBlk i = ∑ c : Fin σ, cbCount D hσ_pos c i := rfl
      _ ≤ ∑ _c : Fin σ, cbBlkLen m σ i.val :=
          Finset.sum_le_sum fun c _ => cbCount_le_blkLen D hσ_pos c i
      _ = σ * cbBlkLen m σ i.val := by simp
      _ ≤ σ * b := Nat.mul_le_mul_left σ cbBlkLen_le
  -- Bound `ps.length ≤ 2 * σ ^ k` via convexity + `card_validContexts_le`
  have hruns_nodup_key : (runs.attach.map fun r =>
      trieContext k (istr D (r.val.head (groupRuns_mem_nonempty _ _ r.val r.2)))).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map, List.length_attach] at hi hj
    simp only [List.getElem_map, List.getElem_attach]
    set r₁ := runs[i]'hi
    set r₂ := runs[j]'hj
    have hr₁_ne := groupRuns_mem_nonempty _ _ r₁ (List.getElem_mem hi)
    have hr₂_ne := groupRuns_mem_nonempty _ _ r₂ (List.getElem_mem hj)
    set u₁ := r₁.head hr₁_ne
    set u₂ := r₂.head hr₂_ne
    have hi1_lt : i + 1 < runs.length := by omega
    set r_mid := runs[i + 1]'hi1_lt
    have hrm_ne := groupRuns_mem_nonempty _ _ r_mid (List.getElem_mem hi1_lt)
    set u_mid := r_mid.head hrm_ne
    have hne_mid : trieContext k (istr D u₁) ≠ trieContext k (istr D u_mid) :=
      groupRuns_adj_ne _ _ i hi1_lt u₁ (List.head_mem hr₁_ne) u_mid (List.head_mem hrm_ne)
    intro heq
    have hord : ∀ (a b' : ℕ) (ha : a < runs.length) (hb' : b' < runs.length),
        a < b' → ∀ x ∈ runs[a]'ha, ∀ y ∈ runs[b']'hb', x ≤ y := by
      intro a b' ha hb' hab' x hx y hy
      have hfl : runs.flatten = List.finRange (m + 1) := groupRuns_flatten _ _
      have hpw : runs.flatten.Pairwise (· < ·) := hfl ▸ List.pairwise_lt_finRange (m + 1)
      obtain ⟨ix, hix, hgx⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨iy, hiy, hgy⟩ := List.mem_iff_getElem.mp hy
      set px := ((runs.take a).map List.length).sum + ix
      set py := ((runs.take b').map List.length).sum + iy
      have htake_le : ((runs.take a).map List.length).sum + (runs[a]'ha).length ≤
          ((runs.take b').map List.length).sum := by
        have hsub : runs.take (a + 1) <+: runs.take b' :=
          List.take_prefix_take_left (l := runs) (by omega)
        rcases hsub with ⟨rest, hrest⟩
        have hlen1 : ((runs.take (a + 1)).map List.length).sum =
            ((runs.take a).map List.length).sum + (runs[a]'ha).length := by
          rw [List.take_succ_eq_append_getElem ha, List.map_append, List.map_singleton,
            List.sum_append, List.sum_singleton]
        rw [← hrest, List.map_append, List.sum_append, hlen1]; omega
      have hget_fl : ∀ (idx : ℕ) (hidx : idx < runs.length) (k' : ℕ)
            (hk' : k' < (runs[idx]'hidx).length),
          ∃ hp : ((runs.take idx).map List.length).sum + k' < runs.flatten.length,
            runs.flatten[((runs.take idx).map List.length).sum + k']'hp =
              (runs[idx]'hidx)[k']'hk' := by
        intro idx hidx k' hk'
        have hsp : runs.flatten =
            (runs.take idx).flatten ++ (runs[idx]'hidx ++ (runs.drop (idx + 1)).flatten) := by
          have h1 := List.take_append_drop idx runs
          have h2 := List.drop_eq_getElem_cons hidx
          conv_lhs => rw [← h1, h2, List.flatten_append, List.flatten_cons]
        have hlp : (runs.take idx).flatten.length = ((runs.take idx).map List.length).sum :=
          List.length_flatten
        refine ⟨by rw [hsp]; simp [hlp]; omega, ?_⟩
        simp only [hsp]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        congr 1; omega
      obtain ⟨hpx, hgpx⟩ := hget_fl a ha ix hix
      obtain ⟨hpy, hgpy⟩ := hget_fl b' hb' iy hiy
      have hlt := List.pairwise_iff_getElem.mp hpw px py hpx hpy (by dsimp [px, py]; omega)
      rw [hgpx, hgpy, hgx, hgy] at hlt
      exact le_of_lt hlt
    have h12 : u₁ ≤ u_mid := hord i (i + 1) hi (by omega) (Nat.lt_succ_self i)
      u₁ (List.head_mem hr₁_ne) u_mid (List.head_mem hrm_ne)
    have h23 : u_mid ≤ u₂ := by
      by_cases hje : i + 1 = j
      · subst hje; exact le_rfl
      · exact hord (i + 1) j (by omega) hj (by omega) u_mid (List.head_mem hrm_ne)
          u₂ (List.head_mem hr₂_ne)
    exact hne_mid (trieContext_convex D k h12 h23 heq).symm
  have hps_len : ps.length ≤ 2 * σ ^ k := by
    dsimp only [ps]
    rw [List.length_map]
    let keys := runs.attach.map fun r =>
      trieContext k (istr D (r.val.head (groupRuns_mem_nonempty _ _ r.val r.2)))
    have hlen_k : runs.length = keys.toFinset.card := by
      rw [List.toFinset_card_of_nodup hruns_nodup_key]
      simp
    rw [hlen_k]
    have hsub : keys.toFinset ⊆
        Finset.univ.filter (fun w : Fin k → Option (Fin σ) => IsValidContext k w) := by
      intro w hw
      rw [List.mem_toFinset] at hw
      rcases List.mem_map.mp hw with ⟨⟨r, hr⟩, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidContext_trieContext k _⟩
    exact (Finset.card_le_card hsub).trans (card_validContexts_le hσ k)
  -- Relate `(ps.map zeroOrderEntropyCost).sum` to `trieEntropyCost D k`
  have hps_cost : (ps.map zeroOrderEntropyCost).sum = trieEntropyCost D k := by
    have hrun_cost : ∀ r (hr : r ∈ runs),
        zeroOrderEntropyCost (r.flatMap edgeAt) =
          zeroOrderEntropyCost (trieContextString D k
            (trieContext k (istr D (r.head (groupRuns_mem_nonempty _ _ r hr))))) := by
      intro r hr
      set w := trieContext k (istr D (r.head (groupRuns_mem_nonempty _ _ r hr)))
      have hconst_r : ∀ u ∈ r, trieContext k (istr D u) = w := fun u hu =>
        groupRuns_const_key _ _ r hr u hu _ (List.head_mem _)
      have huniq_r : ∀ r' ∈ runs, ∀ u ∈ r', trieContext k (istr D u) = w → r' = r := by
        intro r' hr' u hu huw
        obtain ⟨i₁, hi₁, hri₁⟩ := List.mem_iff_getElem.mp hr
        obtain ⟨i₂, hi₂, hri₂⟩ := List.mem_iff_getElem.mp hr'
        by_contra hne_r
        have hne_i : i₁ ≠ i₂ := by
          intro h; subst h; exact hne_r (hri₂.symm.trans hri₁)
        have hkey_eq :
            trieContext k (istr D (r'.head (groupRuns_mem_nonempty _ _ r' hr'))) = w :=
          (groupRuns_const_key _ _ r' hr' _ (List.head_mem _) u hu).trans huw
        have hnd := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hruns_nodup_key)
        have hne1 := groupRuns_mem_nonempty _ _ (runs[i₁]'hi₁) (List.getElem_mem hi₁)
        have hne2 := groupRuns_mem_nonempty _ _ (runs[i₂]'hi₂) (List.getElem_mem hi₂)
        have h1 : trieContext k (istr D ((runs[i₁]'hi₁).head hne1)) = w := by
          simp only [hri₁]; rfl
        have h2 : trieContext k (istr D ((runs[i₂]'hi₂).head hne2)) = w := by
          have := hkey_eq; simp only [← hri₂] at this; exact this
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · have hne_k := hnd i₁ i₂ (by simp [hi₁]) (by simp [hi₂]) hlt
          simp only [List.getElem_map, List.getElem_attach] at hne_k
          exact hne_k (h1.trans h2.symm)
        · have hne_k := hnd i₂ i₁ (by simp [hi₂]) (by simp [hi₁]) hgt
          simp only [List.getElem_map, List.getElem_attach] at hne_k
          exact hne_k (h2.trans h1.symm)
      have hr_nodup : r.Nodup := by
        have hfl_nd : runs.flatten.Nodup := by
          rw [groupRuns_flatten]; exact List.nodup_finRange _
        exact (List.nodup_flatten.mp hfl_nd).1 r hr
      have hcnt_eq : ∀ c : Fin σ,
          (r.flatMap edgeAt).count c = (trieContextString D k w).count c := fun c => by
        rw [hcount_flatMap r hr_nodup c, count_trieContextString D k w c]
        congr 1; ext u
        simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hur, hbc⟩; exact ⟨hconst_r u hur, hbc⟩
        · rintro ⟨huw, hbc⟩
          have hu_fl : u ∈ runs.flatten := by rw [groupRuns_flatten]; exact List.mem_finRange u
          rcases List.mem_flatten.mp hu_fl with ⟨r', hr', hur'⟩
          rw [huniq_r r' hr' u hur' huw] at hur'
          exact ⟨hur', hbc⟩
      have hperm : (r.flatMap edgeAt).Perm (trieContextString D k w) :=
        List.perm_iff_count.mpr hcnt_eq
      exact zeroOrderEntropyCost_perm hperm
    let keyOf : {r // r ∈ runs} → (Fin k → Option (Fin σ)) := fun r =>
      trieContext k (istr D (r.val.head (groupRuns_mem_nonempty _ _ r.val r.2)))
    let keys := runs.attach.map keyOf
    have hps_sum : (ps.map zeroOrderEntropyCost).sum =
        ∑ w ∈ keys.toFinset, zeroOrderEntropyCost (trieContextString D k w) := by
      have h1 : ps.map zeroOrderEntropyCost =
          keys.map (fun w => zeroOrderEntropyCost (trieContextString D k w)) := by
        dsimp only [ps, keys]
        rw [List.map_map, List.map_map,
          ← list_map_attach runs (zeroOrderEntropyCost ∘ fun r => r.flatMap edgeAt)]
        refine List.map_congr_left fun ⟨r, hr⟩ _ => ?_
        simp only [Function.comp_apply, keyOf]
        exact hrun_cost r hr
      rw [h1]
      have haux : ∀ (l : List (Fin k → Option (Fin σ))), l.Nodup →
          (l.map fun w => zeroOrderEntropyCost (trieContextString D k w)).sum =
            ∑ w ∈ l.toFinset, zeroOrderEntropyCost (trieContextString D k w) := by
        intro l hnd; induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
          rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
      exact haux keys hruns_nodup_key
    rw [hps_sum, trieEntropyCost_eq]
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw_not => ?_
    have hcnt0 : ∀ c : Fin σ, (trieContextString D k w).count c = 0 := fun c => by
      rw [count_trieContextString, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ ⟨huw, _⟩
      have hu_fl : u ∈ runs.flatten := by rw [groupRuns_flatten]; exact List.mem_finRange u
      rcases List.mem_flatten.mp hu_fl with ⟨r, hr, hur⟩
      have hkw : keyOf ⟨r, hr⟩ = w :=
        (groupRuns_const_key _ _ r hr _ (List.head_mem _) u hur).trans huw
      apply hw_not
      rw [List.mem_toFinset]
      exact List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, hkw⟩
    have hlen0 : (trieContextString D k w).length = 0 := by
      rw [← sum_count_eq_length]; exact Finset.sum_eq_zero fun c _ => hcnt0 c
    rw [List.eq_nil_of_length_eq_zero hlen0, zeroOrderEntropyCost_nil]
  have hps'_cost : (ps'.map zeroOrderEntropyCost).sum =
      ∑ i : Fin t, ∑ c : Fin σ, entropyTerm (nBlk i) (cbCount D hσ_pos c i) := by
    have haux : ∀ (l : List (Fin t)), l.Nodup →
        ((l.map fun i => (blockVerts i).flatMap edgeAt).map zeroOrderEntropyCost).sum =
          ∑ i ∈ l.toFinset, zeroOrderEntropyCost ((blockVerts i).flatMap edgeAt) := by
      intro l hnd; induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
        rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
    have h1 := haux (List.finRange t) (List.nodup_finRange t)
    simp only [List.toFinset_finRange] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zeroOrderEntropyCost_eq_sum, hlen_block i]
    exact Finset.sum_congr rfl fun c _ => by rw [hcount_block i c]
  have hlem5 := lemma_fixed_length ps ps' (σ * b) hflat_eq hps'_le
  simp only [length_mul_zeroOrderEntropy] at hlem5
  rw [hps_cost, hps'_cost] at hlem5
  have hps_le_R : ((ps.length - 1 : ℕ) : ℝ) * ((σ * b : ℕ) : ℝ) ≤
      2 * ((σ : ℝ) ^ (k + 1)) * (b : ℝ) := by
    have h1 : ps.length - 1 ≤ 2 * σ ^ k := (Nat.sub_le _ _).trans hps_len
    have h2 : ((ps.length - 1 : ℕ) : ℝ) ≤ 2 * (σ : ℝ) ^ k := by exact_mod_cast h1
    have h3 : 2 * (σ : ℝ) ^ k * ((σ * b : ℕ) : ℝ) = 2 * ((σ : ℝ) ^ (k + 1)) * (b : ℝ) := by
      push_cast; rw [pow_succ]; ring
    calc ((ps.length - 1 : ℕ) : ℝ) * ((σ * b : ℕ) : ℝ)
        ≤ (2 * (σ : ℝ) ^ k) * ((σ * b : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = 2 * ((σ : ℝ) ^ (k + 1)) * (b : ℝ) := h3
  linarith

/-! ## Elementary asymptotic decay lemmas (`o(m)`) -/

/-- For every `γ < 1` and `ε > 0`, `m^γ · (⌊log₂(m + 1)⌋ + 1)² ≤ ε · m` for all sufficiently
large `m : ℕ`. -/
theorem rpow_mul_log_sq_le_eps {γ ε : ℝ} (hγ : γ < 1) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      (m : ℝ) ^ γ * ((Nat.log 2 (m + 1) : ℝ) + 1) ^ 2 ≤ ε * (m : ℝ) := by
  set η : ℝ := (1 - γ) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hη4 : 0 < η / 4 := by linarith
  set C : ℝ := (20 / η) ^ 2
  have hC_pos : 0 < C := by positivity
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((C / ε) ^ (2 / η))
  refine ⟨max 4 M₁, fun m hm => ?_⟩
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog_le : (Nat.log 2 (m + 1) : ℝ) + 1 ≤ 5 * Real.log (m : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 (m + 1) ≤ (m : ℝ) + 1 := by
      exact_mod_cast two_pow_log_le (Nat.succ_pos m)
    have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have h1 : (m : ℝ) + 1 ≤ (m : ℝ) * (m : ℝ) := by nlinarith
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hln_pow : (Nat.log 2 (m + 1) : ℝ) * Real.log 2 ≤ 2 * Real.log (m : ℝ) := by
      have h2 := Real.log_le_log (by positivity) (hpow.trans h1)
      rw [Real.log_pow, Real.log_mul hm_pos.ne' hm_pos.ne'] at h2
      linarith
    have hln_m : (1 : ℝ) ≤ Real.log (m : ℝ) := by
      have h2 := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) by linarith)
      rw [Real.log_pow] at h2; push_cast at h2; nlinarith
    nlinarith only [hln2, hln_pow, hln_m, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (m + 1))]
  have hlog_rpow : 5 * Real.log (m : ℝ) ≤ (20 / η) * (m : ℝ) ^ (η / 4) := by
    have h1 : Real.log ((m : ℝ) ^ (η / 4)) ≤ (m : ℝ) ^ (η / 4) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos (η / 4)); linarith
    rw [Real.log_rpow hm_pos] at h1
    have h2 : Real.log (m : ℝ) ≤ (4 / η) * (m : ℝ) ^ (η / 4) := by
      rw [show (4 / η) * (m : ℝ) ^ (η / 4) = (m : ℝ) ^ (η / 4) / (η / 4) by field_simp [hη.ne']]
      exact (le_div_iff₀ hη4).mpr (by linarith)
    calc 5 * Real.log (m : ℝ) ≤ 5 * ((4 / η) * (m : ℝ) ^ (η / 4)) := by linarith
      _ = (20 / η) * (m : ℝ) ^ (η / 4) := by ring
  have hsq : ((Nat.log 2 (m + 1) : ℝ) + 1) ^ 2 ≤ C * (m : ℝ) ^ (η / 2) := by
    have hnn : 0 ≤ (Nat.log 2 (m + 1) : ℝ) + 1 := by positivity
    have h1 : ((Nat.log 2 (m + 1) : ℝ) + 1) ^ 2 ≤ ((20 / η) * (m : ℝ) ^ (η / 4)) ^ 2 :=
      pow_le_pow_left₀ hnn (hlog_le.trans hlog_rpow) 2
    rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (η / 4)) 2, ← Real.rpow_mul hm_pos.le] at h1
    have hexp : η / 4 * (2 : ℕ) = η / 2 := by push_cast; ring
    rwa [hexp] at h1
  have hm_M1 : (C / ε) ^ (2 / η) ≤ (m : ℝ) :=
    hM₁.le.trans (by exact_mod_cast (le_trans (le_max_right 4 M₁) hm))
  have hC_le : C ≤ ε * (m : ℝ) ^ (η / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hm_M1 (by positivity : (0 : ℝ) ≤ η / 2)
    rw [← Real.rpow_mul (by positivity), show (2 / η) * (η / 2) = 1 by field_simp [hη.ne'],
      Real.rpow_one] at h1
    rw [mul_comm]; exact (div_le_iff₀ hε).mp h1
  calc (m : ℝ) ^ γ * ((Nat.log 2 (m + 1) : ℝ) + 1) ^ 2
      ≤ (m : ℝ) ^ γ * (C * (m : ℝ) ^ (η / 2)) :=
        mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hm_pos.le _)
    _ = C * ((m : ℝ) ^ γ * (m : ℝ) ^ (η / 2)) := by ring
    _ ≤ (ε * (m : ℝ) ^ (η / 2)) * ((m : ℝ) ^ γ * (m : ℝ) ^ (η / 2)) :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ = ε * ((m : ℝ) ^ γ * ((m : ℝ) ^ (η / 2) * (m : ℝ) ^ (η / 2))) := by ring
    _ = ε * ((m : ℝ) ^ γ * (m : ℝ) ^ η) := by rw [← Real.rpow_add hm_pos, add_halves]
    _ = ε * (m : ℝ) ^ (γ + η) := by rw [← Real.rpow_add hm_pos]
    _ ≤ ε * (m : ℝ) ^ (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_ge1 ?_) hε.le
        dsimp [η]; linarith
    _ = ε * (m : ℝ) := by rw [Real.rpow_one]

/-- When `2 ≤ σ` and `(σ : ℝ) ≤ (m : ℝ) ^ δ` with `δ < 1`, we automatically have `2 ≤ m`
and `σ ≤ m`. -/
theorem cb_two_le_m_and_sigma_le_m {σ m : ℕ} {δ : ℝ} (hσ : 2 ≤ σ) (hδ1 : δ < 1)
    (hσm : (σ : ℝ) ≤ (m : ℝ) ^ δ) : 2 ≤ m ∧ σ ≤ m := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm_le : m = 0 ∨ m = 1 := by omega
    rcases hm_le with rfl | rfl
    · have h0 : ((0 : ℕ) : ℝ) ^ δ ≤ 1 := by
        by_cases hd : δ = 0
        · simp [hd]
        · simp [Real.zero_rpow hd]
      have h2 : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
      linarith
    · simp only [Nat.cast_one, Real.one_rpow] at hσm
      have h2 : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
      linarith
  have hσ_le : σ ≤ m := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hpow : (m : ℝ) ^ δ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 hδ1.le
    rw [Real.rpow_one] at hpow
    exact_mod_cast hσm.trans hpow
  exact ⟨hm2, hσ_le⟩

end Papers.arxiv_1811_01248
