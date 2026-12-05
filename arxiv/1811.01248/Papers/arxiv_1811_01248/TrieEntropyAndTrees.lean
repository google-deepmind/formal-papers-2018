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

public import Papers.arxiv_1811_01248.Entropy
public import Papers.arxiv_1811_01248.TrieXBW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trie Empirical Entropy, Hon et al. Comparison, and DFS-Numbered Failure/Report Trees

This module formalizes the `k`th-order trie empirical entropy `H_k(T)`, Hon et al.'s
`H_k^*(T)` comparison and counterexample, the refined compression-boosting inequality,
and the DFS-numbered failure and report trees from Sections 2–4 of Dmitry Kosolobov and
Nikita Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.trieEntropyCost`, `trieEntropy`: `k`th-order empirical
  entropy `H_k(T)` of a trie (`main.tex:108`), plus Hon et al.'s `starDictionary` and
  `honTrieEntropy` (`main.tex:201-203`).
* `Papers.arxiv_1811_01248.RootedTreeDFS`: canonical carrier for rooted ordered
  trees with `m` edges whose vertices are numbered in DFS preorder `[0..m]`.
* `Papers.arxiv_1811_01248.failureTree`, `reportLink`, `reportTree`: DFS-numbered
  failure-link and report-link trees (`main.tex:178, 185`).

## Main results

* `Papers.arxiv_1811_01248.trieEntropy_antitone`, `trieEntropy_le_logb`,
  `honTrieEntropy_gt_logb_witness`, and `refined_hon_boosting_bound`
  (`main.tex:108, 203, 205`).
* `Papers.arxiv_1811_01248.reportTree_internalVertices_card_le`: the report tree has
  at most `d` internal vertices (`main.tex:185`).
-/

public section

namespace Papers.arxiv_1811_01248

open Finset
open Cslib.Algorithms.Lean.AhoCorasick

section TrieEntropyAndTrees

variable {σ : ℕ}

/-! ## Trie empirical entropy `H_k(T)` and Hon et al.'s `H_k^*(T)` (`main.tex:108, 201-205`) -/

/-- The length-`k` suffix of `$^k ++ u` (where `none` is `$`). -/
def trieContext (k : ℕ) (u : List (Fin σ)) : Fin k → Option (Fin σ) :=
  fun j => (List.replicate k (none : Option (Fin σ)) ++ u.map some)[u.length + j.val]?.getD none

theorem trieContext_tail (k : ℕ) (u : List (Fin σ)) :
    Fin.tail (trieContext (k + 1) u) = trieContext k u := by
  funext j
  simp only [Fin.tail, trieContext, Fin.val_succ]
  have hrep : List.replicate (k + 1) (none : Option (Fin σ)) =
      none :: List.replicate k none := List.replicate_succ
  rw [hrep, List.cons_append]
  have hidx : u.length + (j.val + 1) = (u.length + j.val) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ]

/-- The string `T_w` of edge labels leaving trie vertices `u` whose `k`-context is `w`,
ordered by Belazzougui vertex index `num(u)` and character `c` (`main.tex:108`). -/
def trieContextString (D : List (List (Fin σ))) (k : ℕ)
    (w : Fin k → Option (Fin σ)) : List (Fin σ) :=
  (List.finRange (trieEdgeCount D + 1)).flatMap fun i =>
    if trieContext k (istr D i) = w then
      (List.finRange σ).filter fun c => bitArrayChar D c i
    else []

/-- Total `k`th-order empirical entropy cost `m · H_k(T) = ∑_w |T_w| H₀(T_w)` (`main.tex:108`). -/
noncomputable def trieEntropyCost (D : List (List (Fin σ))) (k : ℕ) : ℝ :=
  ∑ w : Fin k → Option (Fin σ), zeroOrderEntropyCost (trieContextString D k w)

/-- Explicit sum expansion of `trieEntropyCost`. -/
theorem trieEntropyCost_eq (D : List (List (Fin σ))) (k : ℕ) :
    trieEntropyCost D k =
      ∑ w : Fin k → Option (Fin σ), zeroOrderEntropyCost (trieContextString D k w) := by
  unfold trieEntropyCost; rfl

/-- The `k`th-order empirical entropy `H_k(T)` of the trie `T(D)` (`main.tex:108`). -/
noncomputable def trieEntropy (D : List (List (Fin σ))) (k : ℕ) : ℝ :=
  if trieEdgeCount D = 0 then 0 else trieEntropyCost D k / (trieEdgeCount D : ℝ)

theorem trieEdgeCount_mul_trieEntropy (D : List (List (Fin σ))) (k : ℕ) :
    (trieEdgeCount D : ℝ) * trieEntropy D k = trieEntropyCost D k := by
  unfold trieEntropy
  split_ifs with hm
  · have hnil : ∀ i : Fin (trieEdgeCount D + 1), ∀ c : Fin σ, bitArrayChar D c i = false := by
      intro i c
      by_contra h
      have ht : bitArrayChar D c i = true := by cases hc : bitArrayChar D c i <;> simp_all
      have hpop : popcount (bitArrayB D) = 0 := (popcount_bitArrayB D).trans hm
      have hpos : 0 < popcount (bitArrayB D) := by
        rw [popcount_eq_card_filter]
        refine Finset.card_pos.mpr ⟨⟨c.val * (trieEdgeCount D + 1) + i.val, by
          have hc : c.val + 1 ≤ σ := c.isLt
          have h1 : (c.val + 1) * (trieEdgeCount D + 1) ≤ σ * (trieEdgeCount D + 1) :=
            Nat.mul_le_mul_right _ hc
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩, ?_⟩
        simp [bitArrayB_apply, ht]
      omega
    have hempty : ∀ w : Fin k → Option (Fin σ), trieContextString D k w = [] := by
      intro w
      unfold trieContextString
      rw [List.flatMap_eq_nil_iff]
      intro i _
      split_ifs
      · rw [List.filter_eq_nil_iff]
        intro c _; simp [hnil i c]
      · rfl
    simp [trieEntropyCost, hempty, zeroOrderEntropyCost_nil]
  · have hpos : (trieEdgeCount D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    exact mul_div_cancel₀ _ hpos

theorem count_trieContextString (D : List (List (Fin σ))) (k : ℕ)
    (w : Fin k → Option (Fin σ)) (c : Fin σ) :
    (trieContextString D k w).count c =
      (Finset.univ.filter fun i : Fin (trieEdgeCount D + 1) =>
        trieContext k (istr D i) = w ∧ bitArrayChar D c i = true).card := by
  unfold trieContextString
  have haux : ∀ (l : List (Fin (trieEdgeCount D + 1))), l.Nodup →
      (l.flatMap fun i =>
        if trieContext k (istr D i) = w then
          (List.finRange σ).filter fun c' => bitArrayChar D c' i
        else []).count c =
      (l.toFinset.filter fun i =>
        trieContext k (istr D i) = w ∧ bitArrayChar D c i = true).card := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.count_append, List.toFinset_cons]
      have hnot : a ∉ l.toFinset := by simpa using hnd.1
      rw [ih hnd.2]
      split_ifs with hw
      · have hfc : ((List.finRange σ).filter fun c' => bitArrayChar D c' a).count c =
            if bitArrayChar D c a = true then 1 else 0 := by
          by_cases hca : bitArrayChar D c a = true
          · rw [ite_eq_left hca, List.count_filter (p := fun c' => bitArrayChar D c' a) hca,
              List.count_finRange]
          · rw [ite_eq_right hca]
            exact List.count_eq_zero.mpr fun hm => hca (List.mem_filter.mp hm).2
        rw [hfc]
        by_cases hca : bitArrayChar D c a = true
        · rw [ite_eq_left hca, Finset.filter_insert, ite_eq_left ⟨hw, hca⟩,
            Finset.card_insert_of_notMem (by simp [hnot])]
          omega
        · rw [ite_eq_right hca, Finset.filter_insert, ite_eq_right (by tauto), zero_add]
      · simp only [List.count_nil, zero_add]
        rw [Finset.filter_insert, ite_eq_right (by tauto)]
  have h := haux (List.finRange (trieEdgeCount D + 1)) (List.nodup_finRange _)
  simpa [List.toFinset_finRange] using h

/-- `∑_w |T_w| = m` (`main.tex:108`). -/
theorem sum_length_trieContextString (D : List (List (Fin σ))) (k : ℕ) :
    ∑ w : Fin k → Option (Fin σ), (trieContextString D k w).length = trieEdgeCount D := by
  have hlen : ∀ w : Fin k → Option (Fin σ),
      (trieContextString D k w).length =
        ∑ c : Fin σ, (Finset.univ.filter fun i : Fin (trieEdgeCount D + 1) =>
          trieContext k (istr D i) = w ∧ bitArrayChar D c i = true).card := by
    intro w
    rw [← sum_count_eq_length (trieContextString D k w)]
    exact Finset.sum_congr rfl fun c _ => count_trieContextString D k w c
  simp_rw [hlen]
  rw [Finset.sum_comm]
  have hper_c : ∀ c : Fin σ,
      ∑ w : Fin k → Option (Fin σ),
        (Finset.univ.filter fun i : Fin (trieEdgeCount D + 1) =>
          trieContext k (istr D i) = w ∧ bitArrayChar D c i = true).card =
      (Finset.univ.filter fun i : Fin (trieEdgeCount D + 1) =>
        bitArrayChar D c i = true).card := by
    intro c
    rw [← Finset.card_biUnion (by
      intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (hi₁.1.symm.trans hi₂.1))]
    congr 1; ext i; simp
  simp_rw [hper_c]
  exact sum_card_bitArrayChar_eq_trieEdgeCount D

/-- Monotonicity of trie empirical entropy (`main.tex:108`): `H_{k+1}(T) ≤ H_k(T)`. -/
theorem trieEntropyCost_succ_le (D : List (List (Fin σ))) (k : ℕ) :
    trieEntropyCost D (k + 1) ≤ trieEntropyCost D k := by
  unfold trieEntropyCost
  have hbij : ∑ u : Fin (k + 1) → Option (Fin σ),
        zeroOrderEntropyCost (trieContextString D (k + 1) u) =
      ∑ w : Fin k → Option (Fin σ), ∑ a : Option (Fin σ),
        zeroOrderEntropyCost (trieContextString D (k + 1) (Fin.cons a w)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun u _ => (Fin.tail u, u 0)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro u₁ _ u₂ _ h
      have h1 : Fin.tail u₁ = Fin.tail u₂ := congrArg Prod.fst h
      have h2 : u₁ 0 = u₂ 0 := congrArg Prod.snd h
      rw [← Fin.cons_self_tail u₁, ← Fin.cons_self_tail u₂, h1, h2]
    · intro ⟨w, a⟩ _
      exact ⟨Fin.cons a w, Finset.mem_univ _, by simp⟩
    · intro u _; simp [Fin.cons_self_tail]
  rw [hbij]
  refine Finset.sum_le_sum fun w _ => ?_
  have hperm : (trieContextString D k w).Perm
      ((Finset.univ.toList).map fun a : Option (Fin σ) =>
        trieContextString D (k + 1) (Fin.cons a w)).flatten := by
    rw [List.perm_iff_count]
    intro c
    rw [count_trieContextString D k w c, List.count_flatten, List.map_map]
    have hsum_list : ∀ (l : List (Option (Fin σ))), l.Nodup →
        (l.map (List.count c ∘ fun a =>
            trieContextString D (k + 1) (Fin.cons a w))).sum =
          ∑ a ∈ l.toFinset, (trieContextString D (k + 1) (Fin.cons a w)).count c := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.toFinset_cons]
        rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
    rw [hsum_list _ (Finset.nodup_toList _)]
    simp only [Finset.toList_toFinset, count_trieContextString D (k + 1)]
    rw [← Finset.card_biUnion (by
      intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have h0 := congrFun (hi₁.1.symm.trans hi₂.1) 0
      simp only [Fin.cons_zero] at h0
      exact hne h0)]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hctx, hbc⟩
      refine ⟨trieContext (k + 1) (istr D i) 0, ?_, hbc⟩
      rw [← hctx, ← trieContext_tail k (istr D i)]
      exact (Fin.cons_self_tail _).symm
    · rintro ⟨a, hctx, hbc⟩
      refine ⟨?_, hbc⟩
      rw [← trieContext_tail k (istr D i), hctx, Fin.tail_cons]
  rw [zeroOrderEntropyCost_perm hperm]
  have hent := lemma_entropies ((Finset.univ.toList).map fun a : Option (Fin σ) =>
    trieContextString D (k + 1) (Fin.cons a w))
  simp only [length_mul_zeroOrderEntropy, List.map_map] at hent
  have hsum : (((Finset.univ : Finset (Option (Fin σ))).toList).map
      (zeroOrderEntropyCost ∘ fun a => trieContextString D (k + 1) (Fin.cons a w))).sum =
      ∑ a : Option (Fin σ), zeroOrderEntropyCost (trieContextString D (k + 1) (Fin.cons a w)) := by
    have haux : ∀ (l : List (Option (Fin σ))), l.Nodup →
        (l.map (zeroOrderEntropyCost ∘ fun a =>
            trieContextString D (k + 1) (Fin.cons a w))).sum =
          ∑ a ∈ l.toFinset,
            zeroOrderEntropyCost (trieContextString D (k + 1) (Fin.cons a w)) := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.toFinset_cons]
        rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
    have h0 := haux (Finset.univ : Finset (Option (Fin σ))).toList (Finset.nodup_toList _)
    rw [Finset.toList_toFinset] at h0
    exact h0
  exact hsum ▸ hent

/-- `H_k(T)` is antitone in `k` (`main.tex:108`). -/
theorem trieEntropy_antitone (D : List (List (Fin σ))) :
    Antitone (fun k => trieEntropy D k) := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold trieEntropy
  split_ifs with h
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (trieEntropyCost_succ_le D k) (Nat.cast_nonneg _)

/-- `H_k(T) ≤ log₂ σ` for every `k` and `σ ≥ 1` (`main.tex:108, 205`). -/
theorem trieEntropy_le_logb (D : List (List (Fin σ))) (hσ : 0 < σ) (k : ℕ) :
    trieEntropy D k ≤ Real.logb 2 σ := by
  have : Nonempty (Fin σ) := ⟨⟨0, hσ⟩⟩
  have hcost : trieEntropyCost D k ≤ (trieEdgeCount D : ℝ) * Real.logb 2 σ := by
    unfold trieEntropyCost
    calc ∑ w : Fin k → Option (Fin σ), zeroOrderEntropyCost (trieContextString D k w)
        ≤ ∑ w : Fin k → Option (Fin σ),
            ((trieContextString D k w).length : ℝ) * Real.logb 2 (Fintype.card (Fin σ)) :=
          Finset.sum_le_sum fun w _ => zeroOrderEntropyCost_le_mul_logb_card _
      _ = (∑ w : Fin k → Option (Fin σ), ((trieContextString D k w).length : ℝ)) *
            Real.logb 2 σ := by
          rw [← Finset.sum_mul, Fintype.card_fin]
      _ = (trieEdgeCount D : ℝ) * Real.logb 2 σ := by
          have hlen : ∑ w : Fin k → Option (Fin σ), ((trieContextString D k w).length : ℝ) =
              (trieEdgeCount D : ℝ) := by exact_mod_cast sum_length_trieContextString D k
          rw [hlen]
  unfold trieEntropy
  split_ifs with hm
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hσ)
  · have hm_pos : (0 : ℝ) < trieEdgeCount D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    exact (div_le_iff₀ hm_pos).mpr (by rw [mul_comm]; exact hcost)

/-! ## Context contiguity, count of valid contexts, and refined Hon et al. bound -/

/-- A context `w : Fin k → Option (Fin σ)` is valid (realizable as a suffix of `$^k u`)
iff all `none` (`$`) entries precede all `some c` entries. -/
def IsValidContext (k : ℕ) (w : Fin k → Option (Fin σ)) : Prop :=
  ∀ i j : Fin k, i < j → (w i).isSome → (w j).isSome

instance instDecidableIsValidContext (k : ℕ) :
    DecidablePred (@IsValidContext σ k) := fun w =>
  inferInstanceAs (Decidable (∀ i j : Fin k, i < j → (w i).isSome → (w j).isSome))

theorem isValidContext_trieContext (k : ℕ) (u : List (Fin σ)) :
    IsValidContext k (trieContext k u) := by
  intro i j hij hi
  simp only [trieContext] at hi ⊢
  have hlen : (List.replicate k (none : Option (Fin σ)) ++ u.map some).length = k + u.length := by
    simp
  by_cases h1 : u.length + i.val < k
  · have hget : (List.replicate k (none : Option (Fin σ)) ++ u.map some)[u.length + i.val]? =
        some none := by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [h1]
    simp [hget] at hi
  · have h2 : k ≤ u.length + j.val := by omega
    have hlt : u.length + j.val <
        (List.replicate k (none : Option (Fin σ)) ++ u.map some).length := by
      rw [hlen]; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_append_right (by simp; omega)]
    simp

/-- The number of valid `k`-contexts over alphabet `[0..σ)` equals `∑_{r=0}^k σ^r`,
and is at most `2 · σ^k` for `σ ≥ 2` (`main.tex:234`). -/
theorem card_validContexts_eq (k : ℕ) :
    (Finset.univ.filter fun w : Fin k → Option (Fin σ) => IsValidContext k w).card =
      ∑ r ∈ Finset.range (k + 1), σ ^ r := by
  -- Partition valid contexts by the number `r ∈ [0..k]` of `some` entries (the last `r` entries).
  have hpart : (Finset.univ.filter fun w : Fin k → Option (Fin σ) => IsValidContext k w) =
      (Finset.range (k + 1)).biUnion fun r =>
        Finset.univ.filter fun w : Fin k → Option (Fin σ) =>
          (∀ j : Fin k, (w j).isSome ↔ k - r ≤ j.val) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · intro hw
      set S := Finset.univ.filter fun j : Fin k => (w j).isSome
      refine ⟨S.card, (Finset.card_le_univ S).trans_eq (Fintype.card_fin k), ?_⟩
      -- S is upward closed in Fin k, so S = {j | k - S.card ≤ j}
      intro j
      by_cases hS : S.Nonempty
      · set m0 := S.min' hS
        have hS_eq : S = Finset.univ.filter fun x : Fin k => m0.val ≤ x.val := by
          ext x
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx
            exact Finset.min'_le S x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
          · intro hle
            rcases eq_or_lt_of_le hle with heq | hlt
            · have hx : x = m0 := Fin.ext heq.symm
              rw [hx]
              exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
            · exact hw m0 x hlt (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        have hcard : S.card = k - m0.val := by
          rw [hS_eq]
          have hbij : (Finset.univ.filter fun x : Fin k => m0.val ≤ x.val) =
              (Finset.Ico m0.val k).attach.image fun x =>
                ⟨x.val, (Finset.mem_Ico.mp x.2).2⟩ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Fin.ext_iff]
            constructor
            · intro h; exact ⟨⟨x.val, Finset.mem_Ico.mpr ⟨h, x.isLt⟩⟩, rfl⟩
            · rintro ⟨⟨a, ha⟩, rfl⟩; exact (Finset.mem_Ico.mp ha).1
          rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
            exact congrArg Fin.val h)), Finset.card_attach, Nat.card_Ico]
        have hm0_eq : k - S.card = m0.val := by
          rw [hcard]; have := m0.isLt; omega
        rw [hm0_eq]
        have hmem : j ∈ S ↔ m0.val ≤ j.val := by rw [hS_eq]; simp
        simpa [S] using hmem
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        rw [hS, Finset.card_empty, Nat.sub_zero]
        have hj : ¬ (w j).isSome := by
          intro hc
          have : j ∈ S := by simp [S, hc]
          rw [hS] at this; exact Finset.notMem_empty j this
        exact ⟨fun h => absurd h hj, fun h => by have := j.isLt; omega⟩
    · rintro ⟨r, _, hr⟩ i j hij hi
      rw [hr] at hi ⊢
      exact le_trans hi (le_of_lt hij)
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    -- Bijection with `Fin r → Fin σ`
    have hcard_fn : Fintype.card (Fin r → Fin σ) = σ ^ r := by simp
    rw [← hcard_fn, ← Finset.card_univ]
    refine Finset.card_bij
      (fun (w : Fin k → Option (Fin σ))
           (hw : w ∈ Finset.univ.filter fun w : Fin k → Option (Fin σ) =>
             ∀ j : Fin k, (w j).isSome ↔ k - r ≤ j.val)
           (t : Fin r) =>
        (w ⟨k - r + t.val, by omega⟩).get (by
          exact ((Finset.mem_filter.mp hw).2 ⟨k - r + t.val, by omega⟩).mpr (Nat.le_add_right _ _)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (Finset.mem_filter.mp hw₁).2
      have h2 := (Finset.mem_filter.mp hw₂).2
      funext j
      by_cases hj : k - r ≤ j.val
      · have hs1 : (w₁ j).isSome := (h1 j).mpr hj
        have hs2 : (w₂ j).isSome := (h2 j).mpr hj
        let t : Fin r := ⟨j.val - (k - r), by omega⟩
        have hidx : (⟨k - r + t.val, by omega⟩ : Fin k) = j := Fin.ext (by dsimp [t]; omega)
        have ht := congrFun heq t
        simp only [hidx] at ht
        rw [← Option.some_get hs1, ← Option.some_get hs2, ht]
      · have hn1 : w₁ j = none := Option.not_isSome_iff_eq_none.mp (mt (h1 j).mp hj)
        have hn2 : w₂ j = none := Option.not_isSome_iff_eq_none.mp (mt (h2 j).mp hj)
        rw [hn1, hn2]
    · intro f _
      let w : Fin k → Option (Fin σ) := fun j =>
        if h : k - r ≤ j.val then some (f ⟨j.val - (k - r), by omega⟩) else none
      refine ⟨w, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j; dsimp [w]; split_ifs with h <;> simp [h]
      · funext t
        simp only [w, Nat.le_add_right, ↓reduceDIte, Option.get_some]
        congr 1; apply Fin.ext; simp
  · intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    have hr1 : r₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
    have hr2 : r₂ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this hr₂ hr₁ hne.symm hw₂ hw₁ h2 h1 hr2 hr1 (by omega)
    let j : Fin k := ⟨k - r₂, by omega⟩
    have hs2 : (w j).isSome := (h2 j).mpr le_rfl
    have hs1 : k - r₁ ≤ k - r₂ := (h1 j).mp hs2
    omega

theorem card_validContexts_le (hσ : 2 ≤ σ) (k : ℕ) :
    (Finset.univ.filter fun w : Fin k → Option (Fin σ) => IsValidContext k w).card ≤
      2 * σ ^ k := by
  rw [card_validContexts_eq]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    have hmul : 2 * σ ^ k ≤ σ ^ k * σ := by
      rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hσ
    omega

/-- Contiguity of context segments in the Belazzougui numbering (`main.tex:201, 234`):
if `i₁ ≤ i₂ ≤ i₃` and `istr(i₁)` and `istr(i₃)` share the same `k`-context `w`,
then `istr(i₂)` also has `k`-context `w`. -/
theorem trieContext_convex (D : List (List (Fin σ))) (k : ℕ)
    {i₁ i₂ i₃ : Fin (trieEdgeCount D + 1)} (h12 : i₁ ≤ i₂) (h23 : i₂ ≤ i₃)
    (heq : trieContext k (istr D i₁) = trieContext k (istr D i₃)) :
    trieContext k (istr D i₂) = trieContext k (istr D i₁) := by
  -- Extract the maximal non-sentinel suffix `s` of `trieContext k (istr D i₁)`
  -- and show both `istr D i₁` and `istr D i₃` share the exact same suffix-or-equality structure.
  have hchar : ∀ (u : List (Fin σ)) (j : Fin k),
      trieContext k u j =
        if h : u.length + j.val < k then none
        else some (u[u.length + j.val - k]'(by have := j.isLt; omega)) := by
    intro u j
    simp only [trieContext]
    by_cases hlt : u.length + j.val < k
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [hlt]
    · simp only [hlt, ↓reduceDIte]
      have hbd : u.length + j.val <
          (List.replicate k (none : Option (Fin σ)) ++ u.map some).length := by
        simp; omega
      rw [List.getElem?_eq_getElem hbd, Option.getD_some,
        List.getElem_append_right (by simp; omega)]
      simp
  -- Compare lengths: `u.length ≥ k` vs `u.length < k`
  by_cases hshort : (istr D i₁).length < k
  · -- If `|istr(i₁)| < k`, then `trieContext k (istr D i₁)` determines `istr D i₁` uniquely!
    have hlen3 : (istr D i₃).length = (istr D i₁).length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let j : Fin k := ⟨k - 1 - (istr D i₃).length, by omega⟩
        have h3 : trieContext k (istr D i₃) j = none := by
          rw [hchar]; simp [j]; omega
        have h1 : (trieContext k (istr D i₁) j).isSome := by
          rw [hchar, dite_eq_right (fun hc => by dsimp [j] at hc; omega)]; simp
        rw [heq, h3] at h1; simp at h1
      · let j : Fin k := ⟨k - 1 - (istr D i₁).length, by omega⟩
        have h1 : trieContext k (istr D i₁) j = none := by
          rw [hchar]; simp [j]; omega
        have h3 : (trieContext k (istr D i₃) j).isSome := by
          rw [hchar, dite_eq_right (fun hc => by dsimp [j] at hc; omega)]; simp
        rw [← heq, h1] at h3; simp at h3
    have hstr_eq : istr D i₁ = istr D i₃ := by
      apply List.ext_getElem hlen3.symm
      intro t ht1 ht3
      let j : Fin k := ⟨k - (istr D i₁).length + t, by omega⟩
      have h1 := congrFun heq j
      rw [hchar, hchar, dite_eq_right (fun hc => by dsimp [j] at hc; omega),
        dite_eq_right (fun hc => by dsimp [j] at hc; omega)] at h1
      have hinj := Option.some.inj h1
      have hi1 : (istr D i₁).length + j.val - k = t := by dsimp [j]; omega
      have hi3 : (istr D i₃).length + j.val - k = t := by dsimp [j]; omega
      simpa [hi1, hi3] using hinj
    have hi13 : i₁ = i₃ := istr_injective D hstr_eq
    have hi21 : i₂ = i₁ := le_antisymm (hi13 ▸ h23) h12
    rw [hi21]
  · -- `|istr(i₁)| ≥ k`, so `w` is a genuine length-`k` suffix of both `istr(i₁)` and `istr(i₃)`.
    have hlen3 : k ≤ (istr D i₃).length := by
      by_contra hlt
      let j : Fin k := ⟨0, by omega⟩
      have h3 : trieContext k (istr D i₃) j = none := by
        rw [hchar]; simp [j]; omega
      have h1 : (trieContext k (istr D i₁) j).isSome := by
        rw [hchar, dite_eq_right (fun hc => by dsimp [j] at hc; omega)]; simp
      rw [heq, h3] at h1; simp at h1
    let suf : List (Fin σ) := (istr D i₁).drop ((istr D i₁).length - k)
    have hsuf_len : suf.length = k := by simp [suf]; omega
    have hsuf1 : suf <:+ istr D i₁ := List.drop_suffix _ _
    have hsuf3 : suf <:+ istr D i₃ := by
      have heq_drop : suf = (istr D i₃).drop ((istr D i₃).length - k) := by
        apply List.ext_getElem (by simp [suf]; omega)
        intro t ht1 ht3
        have htk : t < k := by rw [hsuf_len] at ht1; exact ht1
        let j : Fin k := ⟨t, htk⟩
        have h13 := congrFun heq j
        rw [hchar, hchar, dite_eq_right (fun hc => by dsimp [j] at hc; omega),
          dite_eq_right (fun hc => by dsimp [j] at hc; omega)] at h13
        have hinj := Option.some.inj h13
        simp only [suf, List.getElem_drop]
        have he1 : (istr D i₁).length - k + t = (istr D i₁).length + j.val - k := by
          dsimp [j]; omega
        have he3 : (istr D i₃).length - k + t = (istr D i₃).length + j.val - k := by
          dsimp [j]; omega
        simpa [he1, he3] using hinj
      rw [heq_drop]
      exact List.drop_suffix _ _
    -- Since `suf` is a prefix of both `istr(i₁)^r` and `istr(i₃)^r`, and `i₁ ≤ i₂ ≤ i₃`,
    -- `suf` is a prefix of `istr(i₂)^r`!
    have hpre1 : suf.reverse <+: (istr D i₁).reverse :=
      List.reverse_prefix.mpr (by simpa using hsuf1)
    have hpre3 : suf.reverse <+: (istr D i₃).reverse :=
      List.reverse_prefix.mpr (by simpa using hsuf3)
    have hle1 : suf.reverse = (istr D i₂).reverse ∨ listLt suf.reverse (istr D i₂).reverse := by
      have h12' : (istr D i₁).reverse = (istr D i₂).reverse ∨
          listLt (istr D i₁).reverse (istr D i₂).reverse := by
        rcases eq_or_lt_of_le h12 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (istr_strictMono D hlt)
      by_cases he : suf.reverse = (istr D i₁).reverse
      · rwa [he]
      · have hlt_s1 := listLt_of_prefix_ne hpre1 he
        rcases h12' with h | h
        · exact Or.inr (h ▸ hlt_s1)
        · exact Or.inr (listLt_trans hlt_s1 h)
    have hle2 : (istr D i₂).reverse = (istr D i₃).reverse ∨
        listLt (istr D i₂).reverse (istr D i₃).reverse := by
      rcases eq_or_lt_of_le h23 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (istr_strictMono D hlt)
    have hpre2 : suf.reverse <+: (istr D i₂).reverse :=
      prefix_of_listLt_between hpre3 hle1 hle2
    have hsuf2 : suf <:+ istr D i₂ := by simpa using List.reverse_prefix.mp hpre2
    have hlen2 : k ≤ (istr D i₂).length := hsuf_len ▸ hsuf2.length_le
    funext j
    rw [hchar, hchar, dite_eq_right (fun hc => by omega), dite_eq_right (fun hc => by omega)]
    congr 1
    rcases hsuf2 with ⟨p2, hp2⟩
    have hp2_len : p2.length = (istr D i₂).length - k := by
      have := congrArg List.length hp2
      rw [List.length_append, hsuf_len] at this; omega
    have hget2 : (istr D i₂)[(istr D i₂).length + j.val - k]'(by omega) =
        suf[j.val]'(by omega) := by
      have hlen_eq : (istr D i₂).length = (p2 ++ suf).length := congrArg List.length hp2.symm
      have hidx : (p2 ++ suf).length + j.val - k = p2.length + j.val := by
        rw [List.length_append, hsuf_len]; omega
      have hge : p2.length ≤ (p2 ++ suf).length + j.val - k := by omega
      simp only [← hp2, List.getElem_append_right hge]
      congr 1; omega
    rw [hget2]
    simp only [suf, List.getElem_drop]
    congr 1; omega

/-- Refined Hon et al. compression-boosting bound (`main.tex:205`):
for any trie `T(D)` and context order `k`,
`∑_ρ ∑_c n_{c,ρ} log₂ (m_ρ / n_{c,ρ}) ≤ m · H_k(T(D)) + log₂ e`,
where `m_ρ` is the number of trie vertices with `k`-context `ρ` and `n_{c,ρ}` is the
number of `c`-edges leaving them. -/
theorem refined_hon_boosting_bound (D : List (List (Fin σ))) (k : ℕ) :
    let mSeg (ρ : Fin k → Option (Fin σ)) : ℕ :=
      (Finset.univ.filter fun i : Fin (trieEdgeCount D + 1) =>
        trieContext k (istr D i) = ρ).card
    let nChar (ρ : Fin k → Option (Fin σ)) (c : Fin σ) : ℕ :=
      (trieContextString D k ρ).count c
    ∑ ρ : Fin k → Option (Fin σ), ∑ c : Fin σ,
      entropyTerm (mSeg ρ) (nChar ρ c) ≤
      trieEntropyCost D k + Real.logb 2 (Real.exp 1) := by
  intro mSeg nChar
  let nSeg (ρ : Fin k → Option (Fin σ)) : ℕ := (trieContextString D k ρ).length
  have hsum_mSeg : ∑ ρ : Fin k → Option (Fin σ), mSeg ρ = trieEdgeCount D + 1 := by
    dsimp [mSeg]
    rw [← Finset.card_biUnion (by
      intro ρ₁ _ ρ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (hi₁.symm.trans hi₂))]
    have hunion : Finset.univ.biUnion
        (fun ρ : Fin k → Option (Fin σ) => Finset.univ.filter fun i : Fin (trieEdgeCount D + 1) =>
          trieContext k (istr D i) = ρ) = Finset.univ := by ext i; simp
    rw [hunion, Finset.card_fin]
  have hsum_nSeg : ∑ ρ : Fin k → Option (Fin σ), nSeg ρ = trieEdgeCount D :=
    sum_length_trieContextString D k
  -- Per-context inequality using concavity of log₂ (`logb_two_add_le`)
  have hper_rho : ∀ ρ : Fin k → Option (Fin σ),
      ∑ c : Fin σ, entropyTerm (mSeg ρ) (nChar ρ c) ≤
        zeroOrderEntropyCost (trieContextString D k ρ) +
          ((mSeg ρ : ℝ) - (nSeg ρ : ℝ)) * Real.logb 2 (Real.exp 1) := by
    intro ρ
    by_cases hn : nSeg ρ = 0
    · have hzero : ∀ c : Fin σ, nChar ρ c = 0 := fun c =>
        Nat.eq_zero_of_le_zero ((List.count_le_length (a := c) (l := trieContextString D k ρ)).trans
          (le_of_eq hn))
      have hnil_s : trieContextString D k ρ = [] := List.eq_nil_of_length_eq_zero hn
      simp only [hzero, entropyTerm_zero_right, Finset.sum_const_zero, hnil_s,
        zeroOrderEntropyCost_nil, hn, Nat.cast_zero, sub_zero, zero_add]
      exact mul_nonneg (Nat.cast_nonneg _) logb_two_exp_one_pos.le
    · have hn_pos : (0 : ℝ) < nSeg ρ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hm_pos : (0 : ℝ) < mSeg ρ := by
        obtain ⟨c₀, _, hc₀⟩ : ∃ c ∈ (Finset.univ : Finset (Fin σ)), nChar ρ c ≠ 0 := by
          by_contra hall
          push Not at hall
          have h0 : ∑ c : Fin σ, nChar ρ c = 0 := Finset.sum_eq_zero hall
          exact hn (by
            change (trieContextString D k ρ).length = 0
            rw [← sum_count_eq_length (trieContextString D k ρ)]
            exact h0)
        have hcnt := count_trieContextString D k ρ c₀
        have hcard_pos : 0 < (Finset.univ.filter fun i : Fin (trieEdgeCount D + 1) =>
            trieContext k (istr D i) = ρ ∧ bitArrayChar D c₀ i = true).card := by
          rw [← hcnt]; exact Nat.pos_of_ne_zero hc₀
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hcard_pos
        have hm1 : 0 < mSeg ρ := Finset.card_pos.mpr ⟨i₀, by
          simp [(Finset.mem_filter.mp hi₀).2.1]⟩
        exact Nat.cast_pos.mpr hm1
      have hterm : ∀ c : Fin σ,
          entropyTerm (mSeg ρ) (nChar ρ c) ≤
            entropyTerm (nSeg ρ) (nChar ρ c) +
              (nChar ρ c : ℝ) * ((mSeg ρ : ℝ) - (nSeg ρ : ℝ)) / (nSeg ρ : ℝ) *
                Real.logb 2 (Real.exp 1) := by
        intro c
        by_cases hnc : nChar ρ c = 0
        · simp [hnc, entropyTerm_zero_right]
        · have hnc_pos_nat : 0 < nChar ρ c := Nat.pos_of_ne_zero hnc
          have hnc_pos : (0 : ℝ) < nChar ρ c := Nat.cast_pos.mpr hnc_pos_nat
          rw [entropyTerm_eq_of_pos hnc_pos_nat, entropyTerm_eq_of_pos hnc_pos_nat]
          have hlog := logb_two_add_le
            (x := (nSeg ρ : ℝ) / (nChar ρ c : ℝ))
            (d := ((mSeg ρ : ℝ) - (nSeg ρ : ℝ)) / (nChar ρ c : ℝ))
            (div_pos hn_pos hnc_pos)
            (by
              have heq : (nSeg ρ : ℝ) / (nChar ρ c : ℝ) +
                  ((mSeg ρ : ℝ) - (nSeg ρ : ℝ)) / (nChar ρ c : ℝ) =
                  (mSeg ρ : ℝ) / (nChar ρ c : ℝ) := by ring
              rw [heq]; exact div_pos hm_pos hnc_pos)
          have hadd : (nSeg ρ : ℝ) / (nChar ρ c : ℝ) +
              ((mSeg ρ : ℝ) - (nSeg ρ : ℝ)) / (nChar ρ c : ℝ) =
              (mSeg ρ : ℝ) / (nChar ρ c : ℝ) := by ring
          rw [hadd] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hnc_pos.le
          have hrhs : (nChar ρ c : ℝ) *
              (Real.logb 2 ((nSeg ρ : ℝ) / (nChar ρ c : ℝ)) +
                ((mSeg ρ : ℝ) - (nSeg ρ : ℝ)) / (nChar ρ c : ℝ) *
                  Real.logb 2 (Real.exp 1) / ((nSeg ρ : ℝ) / (nChar ρ c : ℝ))) =
              (nChar ρ c : ℝ) * Real.logb 2 ((nSeg ρ : ℝ) / (nChar ρ c : ℝ)) +
                (nChar ρ c : ℝ) * ((mSeg ρ : ℝ) - (nSeg ρ : ℝ)) / (nSeg ρ : ℝ) *
                  Real.logb 2 (Real.exp 1) := by
            field_simp [hnc_pos.ne', hn_pos.ne']
          linarith
      calc ∑ c : Fin σ, entropyTerm (mSeg ρ) (nChar ρ c)
          ≤ ∑ c : Fin σ, (entropyTerm (nSeg ρ) (nChar ρ c) +
              (nChar ρ c : ℝ) * ((mSeg ρ : ℝ) - (nSeg ρ : ℝ)) / (nSeg ρ : ℝ) *
                Real.logb 2 (Real.exp 1)) := Finset.sum_le_sum fun c _ => hterm c
        _ = zeroOrderEntropyCost (trieContextString D k ρ) +
              (∑ c : Fin σ, (nChar ρ c : ℝ)) *
                (((mSeg ρ : ℝ) - (nSeg ρ : ℝ)) / (nSeg ρ : ℝ) *
                  Real.logb 2 (Real.exp 1)) := by
            rw [Finset.sum_add_distrib, zeroOrderEntropyCost_eq_sum]
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by ring
        _ = zeroOrderEntropyCost (trieContextString D k ρ) +
              ((mSeg ρ : ℝ) - (nSeg ρ : ℝ)) * Real.logb 2 (Real.exp 1) := by
            have hsum_c : ∑ c : Fin σ, (nChar ρ c : ℝ) = (nSeg ρ : ℝ) := by
              exact_mod_cast sum_count_eq_length (trieContextString D k ρ)
            rw [hsum_c]
            field_simp [hn_pos.ne']
  calc ∑ ρ : Fin k → Option (Fin σ), ∑ c : Fin σ, entropyTerm (mSeg ρ) (nChar ρ c)
      ≤ ∑ ρ : Fin k → Option (Fin σ),
          (zeroOrderEntropyCost (trieContextString D k ρ) +
            ((mSeg ρ : ℝ) - (nSeg ρ : ℝ)) * Real.logb 2 (Real.exp 1)) :=
        Finset.sum_le_sum fun ρ _ => hper_rho ρ
    _ = trieEntropyCost D k +
          (∑ ρ : Fin k → Option (Fin σ), ((mSeg ρ : ℝ) - (nSeg ρ : ℝ))) *
            Real.logb 2 (Real.exp 1) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
    _ = trieEntropyCost D k + Real.logb 2 (Real.exp 1) := by
        rw [Finset.sum_sub_distrib]
        have hmR : ∑ ρ : Fin k → Option (Fin σ), (mSeg ρ : ℝ) =
            (trieEdgeCount D : ℝ) + 1 := by exact_mod_cast hsum_mSeg
        have hnR : ∑ ρ : Fin k → Option (Fin σ), (nSeg ρ : ℝ) =
            (trieEdgeCount D : ℝ) := by exact_mod_cast hsum_nSeg
        rw [hmR, hnR]; ring

/-! ## Hon et al.'s `H_k^*(T)` definition and counterexample (`main.tex:201-203`) -/

/-- A trie vertex `u` is a leaf of `T(D)` if it has no outgoing trie edges. -/
def isTrieLeaf (D : List (List (Fin σ))) (u : List (Fin σ)) : Prop :=
  IsNode D u ∧ ∀ c : Fin σ, ¬ IsNode D (u ++ [c])

instance instDecidableIsTrieLeaf (D : List (List (Fin σ))) :
    DecidablePred (isTrieLeaf D) := fun u =>
  inferInstanceAs (Decidable (IsNode D u ∧ ∀ c : Fin σ, ¬ IsNode D (u ++ [c])))

/-- The number of leaves `ℓ` in `T(D)`. -/
def trieLeafCount (D : List (List (Fin σ))) : ℕ :=
  ((trieNodes D).filter fun u => isTrieLeaf D u).card

/-- Every trie has at least `1` leaf (a maximum-length node is always a leaf). -/
theorem trieLeafCount_pos (D : List (List (Fin σ))) : 0 < trieLeafCount D := by
  obtain ⟨u, hu_mem, hmax⟩ :=
    Finset.exists_max_image (trieNodes D) List.length ⟨[], nil_mem_trieNodes D⟩
  refine Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu_mem, mem_trieNodes_iff.mp hu_mem, ?_⟩⟩
  intro c hc
  have hle := hmax (u ++ [c]) (mem_trieNodes_iff.mpr hc)
  simp at hle

/-- The `$`-extended dictionary `D^*` over `Fin (σ + 1)` obtained from `T(D)` by attaching
a leaf edge labeled `$ = σ` to every leaf of `T(D)` (`main.tex:201`). -/
def starDictionary (D : List (List (Fin σ))) : List (List (Fin (σ + 1))) :=
  let lift : List (Fin σ) → List (Fin (σ + 1)) := List.map Fin.castSucc
  let dollar : Fin (σ + 1) := Fin.last σ
  D.map lift ++
    ((istrList D).filter fun u => decide (isTrieLeaf D u)).map fun u => lift u ++ [dollar]

/-- Hon et al.'s `k`th-order empirical entropy `H_k^*(T) = ((m + ℓ) / (m + 1)) H_k(T^*)`
(`main.tex:201`). -/
noncomputable def honTrieEntropy (D : List (List (Fin σ))) (k : ℕ) : ℝ :=
  ((trieEdgeCount D + trieLeafCount D : ℕ) : ℝ) / ((trieEdgeCount D + 1 : ℕ) : ℝ) *
    trieEntropy (starDictionary D) k

/-- `H_k^*(T) ≥ H_k(T^*)` for every trie `T(D)` (`main.tex:201`). -/
theorem honTrieEntropy_ge_star (D : List (List (Fin σ))) (k : ℕ) :
    trieEntropy (starDictionary D) k ≤ honTrieEntropy D k := by
  unfold honTrieEntropy
  have hleaf : 1 ≤ trieLeafCount D := trieLeafCount_pos D
  have hratio : (1 : ℝ) ≤
      ((trieEdgeCount D + trieLeafCount D : ℕ) : ℝ) / ((trieEdgeCount D + 1 : ℕ) : ℝ) := by
    rw [one_le_div (by positivity)]
    exact_mod_cast Nat.add_le_add_left hleaf (trieEdgeCount D)
  have hnonneg : 0 ≤ trieEntropy (starDictionary D) k := by
    unfold trieEntropy
    split_ifs
    · exact le_rfl
    · exact div_nonneg
        (Finset.sum_nonneg fun _ _ => zeroOrderEntropyCost_nonneg _)
        (Nat.cast_nonneg _)
  nlinarith

/-- Concrete counterexample to `H_k^*(T) ≤ log₂ σ` (`main.tex:203`):
for the complete binary trie of height `2` over `{0, 1}`, `H_1(T) = log₂ 2 = 1`, whereas
`H_1(T^*) > log₂ 2` and hence `H_1^*(T) > log₂ 2`. -/
def completeBinaryHeightTwo : List (List (Fin 2)) :=
  [[0, 0], [0, 1], [1, 0], [1, 1]]

private theorem count_trieContextString_eq_card_nodes (D : List (List (Fin σ))) (k : ℕ)
    (w : Fin k → Option (Fin σ)) (c : Fin σ) :
    (trieContextString D k w).count c =
      ((trieNodes D).filter fun u => trieContext k u = w ∧ IsNode D (u ++ [c])).card := by
  rw [count_trieContextString]
  refine Finset.card_bij (fun i _ => istr D i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_trieNodes_iff] at hi ⊢
    exact ⟨isNode_istr D i, hi.1, (bitArrayChar_eq_true_iff D c i).mp hi.2⟩
  · intro i₁ _ i₂ _ h; exact istr_injective D h
  · intro u hu
    simp only [Finset.mem_filter, mem_trieNodes_iff] at hu
    refine ⟨num D u hu.1, ?_, istr_num D hu.1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, istr_num, bitArrayChar_eq_true_iff]
    exact hu.2

theorem honTrieEntropy_gt_logb_witness :
    trieEntropy completeBinaryHeightTwo 1 = Real.logb 2 (2 : ℕ) ∧
    Real.logb 2 (2 : ℕ) < trieEntropy (starDictionary completeBinaryHeightTwo) 1 ∧
    Real.logb 2 (2 : ℕ) < honTrieEntropy completeBinaryHeightTwo 1 := by
  have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    norm_num [Real.logb_self_eq_one]
  -- Characterize `IsNode completeBinaryHeightTwo` explicitly.
  have hisNode_orig : ∀ u : List (Fin 2),
      IsNode completeBinaryHeightTwo u ↔ u.length ≤ 2 := by
    intro u
    constructor
    · rintro (rfl | ⟨p, hp, hpre⟩)
      · simp
      · have hp2 : p.length = 2 := by
          simp only [completeBinaryHeightTwo, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> rfl
        exact hpre.length_le.trans hp2.le
    · intro hlen
      match u with
      | [] => exact Or.inl rfl
      | [a] =>
        fin_cases a
        · exact Or.inr ⟨[0, 0], by simp [completeBinaryHeightTwo], ⟨[0], rfl⟩⟩
        · exact Or.inr ⟨[1, 0], by simp [completeBinaryHeightTwo], ⟨[0], rfl⟩⟩
      | [a, b] =>
        fin_cases a <;> fin_cases b
        · exact Or.inr ⟨[0, 0], by simp [completeBinaryHeightTwo], ⟨[], by simp⟩⟩
        · exact Or.inr ⟨[0, 1], by simp [completeBinaryHeightTwo], ⟨[], by simp⟩⟩
        · exact Or.inr ⟨[1, 0], by simp [completeBinaryHeightTwo], ⟨[], by simp⟩⟩
        · exact Or.inr ⟨[1, 1], by simp [completeBinaryHeightTwo], ⟨[], by simp⟩⟩
      | _ :: _ :: _ :: _ => simp at hlen
  let nodesOrig : Finset (List (Fin 2)) :=
    {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]}
  have hnodes_orig : trieNodes completeBinaryHeightTwo = nodesOrig := by
    ext u
    rw [mem_trieNodes_iff, hisNode_orig]
    simp only [nodesOrig, Finset.mem_insert, Finset.mem_singleton]
    match u with
    | [] => simp
    | [a] => fin_cases a <;> simp
    | [a, b] => fin_cases a <;> fin_cases b <;> simp
    | _ :: _ :: _ :: _ => simp
  have hm : trieEdgeCount completeBinaryHeightTwo = 6 := by
    have hcard := card_trieNodes_eq_succ completeBinaryHeightTwo
    rw [hnodes_orig] at hcard
    have h7 : nodesOrig.card = 7 := by decide
    omega
  -- Characterize leaves of `completeBinaryHeightTwo`: precisely the 4 length-2 strings.
  have hleaf_orig : ∀ u : List (Fin 2),
      isTrieLeaf completeBinaryHeightTwo u ↔ u.length = 2 := by
    intro u
    simp only [isTrieLeaf, hisNode_orig]
    constructor
    · rintro ⟨hle, hno⟩
      by_contra hne
      exact hno 0 (by simp; omega)
    · intro heq
      exact ⟨heq.le, fun c hc => by simp [heq] at hc⟩
  -- Characterize `IsNode (starDictionary completeBinaryHeightTwo)`:
  -- either a lifted string of length ≤ 2, or `[a, b, 2]` for `a, b ∈ {0, 1}`.
  let nodesStar : Finset (List (Fin 3)) :=
    {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1],
      [0, 0, 2], [0, 1, 2], [1, 0, 2], [1, 1, 2]}
  have hisNode_star : ∀ u : List (Fin 3),
      IsNode (starDictionary completeBinaryHeightTwo) u ↔ u ∈ nodesStar := by
    intro u
    have hmem_star : ∀ p : List (Fin 3), p ∈ starDictionary completeBinaryHeightTwo ↔
        p ∈ ({[0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 2], [0, 1, 2], [1, 0, 2], [1, 1, 2]} :
          Finset (List (Fin 3))) := by
      intro p
      simp only [starDictionary, List.mem_append, List.mem_map, List.mem_filter, mem_istrList_iff,
        completeBinaryHeightTwo, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (⟨q, hq, rfl⟩ | ⟨q, ⟨_, hq2⟩, rfl⟩)
        · rcases hq with rfl | rfl | rfl | rfl <;> decide
        · have hql : q.length = 2 := (hleaf_orig q).mp (of_decide_eq_true hq2)
          match q with
          | [a, b] => fin_cases a <;> fin_cases b <;> decide
          | [] | [_] | _ :: _ :: _ :: _ => simp at hql
      · intro hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨[0, 0], Or.inl rfl, rfl⟩
        · exact Or.inl ⟨[0, 1], Or.inr (Or.inl rfl), rfl⟩
        · exact Or.inl ⟨[1, 0], Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact Or.inl ⟨[1, 1], Or.inr (Or.inr (Or.inr rfl)), rfl⟩
        · exact Or.inr ⟨[0, 0], ⟨(hisNode_orig _).mpr (by decide),
            decide_eq_true ((hleaf_orig _).mpr rfl)⟩, rfl⟩
        · exact Or.inr ⟨[0, 1], ⟨(hisNode_orig _).mpr (by decide),
            decide_eq_true ((hleaf_orig _).mpr rfl)⟩, rfl⟩
        · exact Or.inr ⟨[1, 0], ⟨(hisNode_orig _).mpr (by decide),
            decide_eq_true ((hleaf_orig _).mpr rfl)⟩, rfl⟩
        · exact Or.inr ⟨[1, 1], ⟨(hisNode_orig _).mpr (by decide),
            decide_eq_true ((hleaf_orig _).mpr rfl)⟩, rfl⟩
    simp only [IsNode, hmem_star]
    constructor
    · rintro (rfl | ⟨p, hp, hpre⟩)
      · decide
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · have htake := List.prefix_iff_eq_take.mp hpre
          have hlen : u.length ≤ 3 := by
            have := hpre.length_le; simp at this; omega
          have hcase : u.length = 0 ∨ u.length = 1 ∨ u.length = 2 ∨ u.length = 3 := by omega
          rcases hcase with h0 | h1 | h2 | h3
          · rw [htake, h0]; decide
          · rw [htake, h1]; decide
          · rw [htake, h2]; decide
          · rw [htake, h3]; decide
    · intro hu
      simp only [nodesStar, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨[0, 0], by decide, ⟨[0], rfl⟩⟩
      · exact Or.inr ⟨[1, 0], by decide, ⟨[0], rfl⟩⟩
      · exact Or.inr ⟨[0, 0], by decide, ⟨[], by simp⟩⟩
      · exact Or.inr ⟨[0, 1], by decide, ⟨[], by simp⟩⟩
      · exact Or.inr ⟨[1, 0], by decide, ⟨[], by simp⟩⟩
      · exact Or.inr ⟨[1, 1], by decide, ⟨[], by simp⟩⟩
      · exact Or.inr ⟨[0, 0, 2], by decide, ⟨[], by simp⟩⟩
      · exact Or.inr ⟨[0, 1, 2], by decide, ⟨[], by simp⟩⟩
      · exact Or.inr ⟨[1, 0, 2], by decide, ⟨[], by simp⟩⟩
      · exact Or.inr ⟨[1, 1, 2], by decide, ⟨[], by simp⟩⟩
  have hnodes_star : trieNodes (starDictionary completeBinaryHeightTwo) = nodesStar := by
    ext u; rw [mem_trieNodes_iff, hisNode_star]
  have hm_star : trieEdgeCount (starDictionary completeBinaryHeightTwo) = 10 := by
    have hcard := card_trieNodes_eq_succ (starDictionary completeBinaryHeightTwo)
    rw [hnodes_star] at hcard
    have h11 : nodesStar.card = 11 := by decide
    omega
  -- Compute `trieContextString` counts for `completeBinaryHeightTwo`.
  have hcnt_orig : ∀ (w : Fin 1 → Option (Fin 2)) (c : Fin 2),
      (trieContextString completeBinaryHeightTwo 1 w).count c =
        (nodesOrig.filter fun u => trieContext 1 u = w ∧ (u ++ [c]).length ≤ 2).card := by
    intro w c
    rw [count_trieContextString_eq_card_nodes, hnodes_orig]
    congr 1; ext u; simp [hisNode_orig]
  have hc0 : (trieContextString completeBinaryHeightTwo 1 (fun _ => none)).count (0 : Fin 2) = 1 ∧
      (trieContextString completeBinaryHeightTwo 1 (fun _ => none)).count (1 : Fin 2) = 1 := by
    rw [hcnt_orig, hcnt_orig]; decide
  have hc1 : (trieContextString completeBinaryHeightTwo 1 (fun _ => some 0)).count (0 : Fin 2) = 1 ∧
      (trieContextString completeBinaryHeightTwo 1 (fun _ => some 0)).count (1 : Fin 2) = 1 := by
    rw [hcnt_orig, hcnt_orig]; decide
  have hc2 : (trieContextString completeBinaryHeightTwo 1 (fun _ => some 1)).count (0 : Fin 2) = 1 ∧
      (trieContextString completeBinaryHeightTwo 1 (fun _ => some 1)).count (1 : Fin 2) = 1 := by
    rw [hcnt_orig, hcnt_orig]; decide
  have hl0 : (trieContextString completeBinaryHeightTwo 1 (fun _ => none)).length = 2 := by
    rw [← sum_count_eq_length, Fin.sum_univ_two, hc0.1, hc0.2]
  have hl1 : (trieContextString completeBinaryHeightTwo 1 (fun _ => some 0)).length = 2 := by
    rw [← sum_count_eq_length, Fin.sum_univ_two, hc1.1, hc1.2]
  have hl2 : (trieContextString completeBinaryHeightTwo 1 (fun _ => some 1)).length = 2 := by
    rw [← sum_count_eq_length, Fin.sum_univ_two, hc2.1, hc2.2]
  have hcost_orig : trieEntropyCost completeBinaryHeightTwo 1 = 6 := by
    unfold trieEntropyCost
    have huniv : (Finset.univ : Finset (Fin 1 → Option (Fin 2))) =
        {fun _ => none, fun _ => some 0, fun _ => some 1} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h0 : w 0 with
      | none => left; funext i; fin_cases i; exact h0
      | some c =>
        fin_cases c
        · right; left; funext i; fin_cases i; exact h0
        · right; right; funext i; fin_cases i; exact h0
    rw [huniv]
    have hne01 : (fun _ : Fin 1 => (none : Option (Fin 2))) ≠ fun _ => some 0 := by
      intro h; have := congrFun h 0; cases this
    have hne02 : (fun _ : Fin 1 => (none : Option (Fin 2))) ≠ fun _ => some 1 := by
      intro h; have := congrFun h 0; cases this
    have hne12 : (fun _ : Fin 1 => (some (0 : Fin 2))) ≠ fun _ => some 1 := by
      intro h; exact absurd (Option.some.inj (congrFun h 0)) (by decide)
    rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
      Finset.sum_singleton]
    have h2 : ∀ s : List (Fin 2), s.length = 2 → s.count 0 = 1 → s.count 1 = 1 →
        zeroOrderEntropyCost s = 2 := by
      intro s hsl hs0 hs1
      rw [zeroOrderEntropyCost_eq_sum, Fin.sum_univ_two, hsl, hs0, hs1,
        entropyTerm_eq_of_pos (n := 2) (m := 1) (by norm_num)]
      have hdiv : ((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
      rw [hdiv, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [h2 _ hl0 hc0.1 hc0.2, h2 _ hl1 hc1.1 hc1.2, h2 _ hl2 hc2.1 hc2.2]
    norm_num
  have horig : trieEntropy completeBinaryHeightTwo 1 = Real.logb 2 (2 : ℕ) := by
    rw [trieEntropy, hm, hcost_orig, hlog2]; norm_num
  -- Compute counts for `starDictionary completeBinaryHeightTwo` on contexts `some 0` and `some 1`.
  have hcnt_star : ∀ (w : Fin 1 → Option (Fin 3)) (c : Fin 3),
      (trieContextString (starDictionary completeBinaryHeightTwo) 1 w).count c =
        (nodesStar.filter fun u => trieContext 1 u = w ∧ (u ++ [c]) ∈ nodesStar).card := by
    intro w c
    rw [count_trieContextString_eq_card_nodes, hnodes_star]
    congr 1; ext u; simp [hisNode_star]
  have hs0_c : (trieContextString (starDictionary completeBinaryHeightTwo) 1
      (fun _ => some (0 : Fin 3))).count 0 = 1 ∧
      (trieContextString (starDictionary completeBinaryHeightTwo) 1
      (fun _ => some (0 : Fin 3))).count 1 = 1 ∧
      (trieContextString (starDictionary completeBinaryHeightTwo) 1
      (fun _ => some (0 : Fin 3))).count 2 = 2 := by
    rw [hcnt_star, hcnt_star, hcnt_star]; decide
  have hs1_c : (trieContextString (starDictionary completeBinaryHeightTwo) 1
      (fun _ => some (1 : Fin 3))).count 0 = 1 ∧
      (trieContextString (starDictionary completeBinaryHeightTwo) 1
      (fun _ => some (1 : Fin 3))).count 1 = 1 ∧
      (trieContextString (starDictionary completeBinaryHeightTwo) 1
      (fun _ => some (1 : Fin 3))).count 2 = 2 := by
    rw [hcnt_star, hcnt_star, hcnt_star]; decide
  have hs0_len : (trieContextString (starDictionary completeBinaryHeightTwo) 1
      (fun _ => some (0 : Fin 3))).length = 4 := by
    rw [← sum_count_eq_length, Fin.sum_univ_three, hs0_c.1, hs0_c.2.1, hs0_c.2.2]
  have hs1_len : (trieContextString (starDictionary completeBinaryHeightTwo) 1
      (fun _ => some (1 : Fin 3))).length = 4 := by
    rw [← sum_count_eq_length, Fin.sum_univ_three, hs1_c.1, hs1_c.2.1, hs1_c.2.2]
  have hcost4 : ∀ s : List (Fin 3), s.length = 4 → s.count 0 = 1 → s.count 1 = 1 →
      s.count 2 = 2 → zeroOrderEntropyCost s = 6 := by
    intro s hsl h0 h1 h2
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    rw [zeroOrderEntropyCost_eq_sum, Fin.sum_univ_three, hsl, h0, h1, h2,
      entropyTerm_eq_of_pos (n := 4) (m := 1) (by norm_num),
      entropyTerm_eq_of_pos (n := 4) (m := 2) (by norm_num)]
    have hdiv1 : ((4 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 4 := by norm_num
    have hdiv2 : ((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hdiv1, hdiv2, hlog4, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hstar_cost_ge : 12 ≤ trieEntropyCost (starDictionary completeBinaryHeightTwo) 1 := by
    unfold trieEntropyCost
    let w0 : Fin 1 → Option (Fin 3) := fun _ => some 0
    let w1 : Fin 1 → Option (Fin 3) := fun _ => some 1
    have hne : w0 ≠ w1 := fun h => absurd (Option.some.inj (congrFun h 0)) (by decide)
    have hsub : ({w0, w1} : Finset (Fin 1 → Option (Fin 3))) ⊆ Finset.univ := Finset.subset_univ _
    have hge := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun w => zeroOrderEntropyCost (trieContextString
        (starDictionary completeBinaryHeightTwo) 1 w))
      hsub (fun _ _ _ => zeroOrderEntropyCost_nonneg _)
    rw [Finset.sum_pair hne, hcost4 _ hs0_len hs0_c.1 hs0_c.2.1 hs0_c.2.2,
      hcost4 _ hs1_len hs1_c.1 hs1_c.2.1 hs1_c.2.2] at hge
    linarith
  have hstar_gt : Real.logb 2 (2 : ℕ) < trieEntropy (starDictionary completeBinaryHeightTwo) 1 := by
    rw [hlog2, trieEntropy, hm_star]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
    linarith
  exact ⟨horig, hstar_gt, lt_of_lt_of_le hstar_gt (honTrieEntropy_ge_star _ 1)⟩

/-! ## DFS-numbered rooted trees, failure tree, and report tree (`main.tex:178, 185`) -/

/-- A rooted ordered tree with `m` edges (`m + 1` vertices) whose vertices are represented
by their DFS preorder numbers `0, 1, …, m` (`main.tex:178, 182, 189, 310`). -/
@[ext]
structure RootedTreeDFS (m : ℕ) where
  /-- Parent of each vertex (with `parent 0 = 0` by convention at the root). -/
  parent : Fin (m + 1) → Fin (m + 1)
  /-- Root `0` maps to itself. -/
  parent_zero : parent 0 = 0
  /-- Every non-root vertex has a strictly smaller parent in DFS preorder. -/
  parent_lt : ∀ v : Fin (m + 1), 0 < v.val → (parent v).val < v.val
  /-- DFS preorder non-crossing property: if `parent b < a < b`, then `parent b ≤ parent a`. -/
  dfs_order : ∀ a b : Fin (m + 1), a.val < b.val → (parent b).val < a.val →
    (parent b).val ≤ (parent a).val

/-- The set of internal vertices of a `RootedTreeDFS m` (vertices that have at least one child). -/
def RootedTreeDFS.internalVertices {m : ℕ} (T : RootedTreeDFS m) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun u => ∃ v : Fin (m + 1), 0 < v.val ∧ T.parent v = u

/-- Characterization of membership in `T.internalVertices`. -/
theorem RootedTreeDFS.mem_internalVertices_iff {m : ℕ} (T : RootedTreeDFS m) (u : Fin (m + 1)) :
    u ∈ T.internalVertices ↔ ∃ v : Fin (m + 1), 0 < v.val ∧ T.parent v = u := by
  simp [RootedTreeDFS.internalVertices]

/-- Finiteness of DFS-numbered rooted trees on `m + 1` vertices (via injection into `parent`). -/
noncomputable instance instFintypeRootedTreeDFS (m : ℕ) : Fintype (RootedTreeDFS m) :=
  Fintype.ofInjective (fun T => T.parent) (fun _ _ h => RootedTreeDFS.ext h)

/-- Ancestor relation in `RootedTreeDFS m` (reflexive-transitive closure of `parent`,
computed by iterating `parent` up to `m` steps). -/
def RootedTreeDFS.isAncestor {m : ℕ} (T : RootedTreeDFS m) (u v : Fin (m + 1)) : Prop :=
  ∃ k : ℕ, T.parent^[k] v = u

/-- Characterization of the ancestor relation via iterated parent pointers. -/
theorem RootedTreeDFS.isAncestor_iff {m : ℕ} (T : RootedTreeDFS m) (u v : Fin (m + 1)) :
    T.isAncestor u v ↔ ∃ k : ℕ, T.parent^[k] v = u := Iff.rfl

theorem RootedTreeDFS.isAncestor_refl {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) :
    T.isAncestor v v := ⟨0, rfl⟩

theorem RootedTreeDFS.isAncestor_parent {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) :
    T.isAncestor (T.parent v) v := ⟨1, rfl⟩

theorem RootedTreeDFS.isAncestor_trans {m : ℕ} (T : RootedTreeDFS m) {u v w : Fin (m + 1)}
    (h1 : T.isAncestor u v) (h2 : T.isAncestor v w) : T.isAncestor u w := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  exact ⟨k1 + k2, Function.iterate_add_apply T.parent k1 k2 w⟩

theorem RootedTreeDFS.parent_le {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) :
    (T.parent v).val ≤ v.val := by
  by_cases hv : 0 < v.val
  · exact le_of_lt (T.parent_lt v hv)
  · have hv0 : v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hv0, T.parent_zero]

theorem RootedTreeDFS.val_le_of_isAncestor {m : ℕ} (T : RootedTreeDFS m) {u v : Fin (m + 1)}
    (h : T.isAncestor u v) : u.val ≤ v.val := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (T.parent_le _).trans ih

/-- Every vertex has root `0` as an ancestor. -/
theorem RootedTreeDFS.zero_isAncestor {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) :
    T.isAncestor 0 v := by
  suffices ∀ n (v : Fin (m + 1)), v.val ≤ n → T.isAncestor 0 v from this v.val v le_rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hv0]; exact T.isAncestor_refl 0
  | succ n ih =>
    intro v hv
    by_cases h0 : v.val = 0
    · have hv0 : v = 0 := Fin.ext h0; rw [hv0]; exact T.isAncestor_refl 0
    · have hlt := T.parent_lt v (Nat.pos_of_ne_zero h0)
      exact T.isAncestor_trans (ih (T.parent v) (by omega)) (T.isAncestor_parent v)

/-- Subtree convexity in DFS preorder: if `u` is an ancestor of `w` and `u ≤ x ≤ w`,
then `u` is an ancestor of `x`. -/
theorem RootedTreeDFS.isAncestor_of_between {m : ℕ} (T : RootedTreeDFS m) {u x w : Fin (m + 1)}
    (huw : T.isAncestor u w) (hux : u.val ≤ x.val) (hxw : x.val ≤ w.val) :
    T.isAncestor u x := by
  suffices ∀ d (x : Fin (m + 1)), x.val - u.val ≤ d → u.val ≤ x.val → x.val ≤ w.val →
      T.isAncestor u x from this (x.val - u.val) x le_rfl hux hxw
  intro d
  induction d with
  | zero =>
    intro x hd hux _
    have hx : x = u := Fin.ext (by omega)
    rw [hx]; exact T.isAncestor_refl u
  | succ d ih =>
    intro x hd hux hxw
    rcases eq_or_lt_of_le hux with hux_eq | hux_lt
    · have hx : x = u := Fin.ext hux_eq.symm
      rw [hx]; exact T.isAncestor_refl u
    · rcases eq_or_lt_of_le hxw with hxw_eq | hxw_lt
      · have hx : x = w := Fin.ext hxw_eq
        rw [hx]; exact huw
      · -- Walk up from w to u to find the first step dropping to ≤ x
        rcases huw with ⟨k, hk⟩
        have hex : ∃ b : Fin (m + 1), x.val < b.val ∧ (T.parent b).val ≤ x.val ∧
            T.isAncestor u (T.parent b) := by
          suffices ∀ k (w : Fin (m + 1)), x.val < w.val → T.parent^[k] w = u →
              ∃ b : Fin (m + 1), x.val < b.val ∧ (T.parent b).val ≤ x.val ∧
                T.isAncestor u (T.parent b) from this k w hxw_lt hk
          intro k
          induction k with
          | zero =>
            intro w hxw' hk'
            simp only [Function.iterate_zero, id_eq] at hk'
            rw [hk'] at hxw'; omega
          | succ k ihk =>
            intro w hxw' hk'
            rw [Function.iterate_succ_apply] at hk'
            have hpw_anc : T.isAncestor u (T.parent w) := ⟨k, hk'⟩
            by_cases hle : (T.parent w).val ≤ x.val
            · exact ⟨w, hxw', hle, hpw_anc⟩
            · exact ihk (T.parent w) (by omega) hk'
        obtain ⟨b, hxb, hpb_le, hupb_anc⟩ := hex
        have hupb : u.val ≤ (T.parent b).val := T.val_le_of_isAncestor hupb_anc
        rcases eq_or_lt_of_le hpb_le with hpb_eq | hpb_lt
        · have hx_eq : x = T.parent b := Fin.ext hpb_eq.symm
          rw [hx_eq]; exact hupb_anc
        · have hle_px : (T.parent b).val ≤ (T.parent x).val := T.dfs_order x b hxb hpb_lt
          have hpx_lt : (T.parent x).val < x.val := T.parent_lt x (by omega)
          exact T.isAncestor_trans
            (ih (T.parent x) (by omega) (le_trans hupb hle_px) (by omega))
            (T.isAncestor_parent x)

/-- Failure-link tree `F(D)` of the Aho–Corasick automaton (`main.tex:178`):
`parent(v) = num(failure(istr(v)))`, with Belazzougui numbering `num` as a DFS preorder. -/
def failureTree (D : List (List (Fin σ))) : RootedTreeDFS (trieEdgeCount D) where
  parent v := num D (failure D (istr D v)) (isNode_failure D (istr D v))
  parent_zero := num_eq_zero_of_eq_nil D _ (by rw [istr_zero, failure_nil])
  parent_lt v hv := by
    have hv_ne : istr D v ≠ [] := by
      intro hnil
      have hv0 : v = 0 := istr_injective D (by rw [hnil, istr_zero])
      rw [hv0] at hv; exact lt_irrefl 0 hv
    have hsuf := failure_suffix D (istr D v)
    have hlt_len := length_failure_lt D hv_ne
    have hne : (failure D (istr D v)).reverse ≠ (istr D v).reverse := fun h => by
      have := congrArg List.length h
      simp at this; omega
    have hpre : (failure D (istr D v)).reverse <+: (istr D v).reverse :=
      List.reverse_prefix.mpr (by simpa using hsuf)
    have hrev_lt : listLt (failure D (istr D v)).reverse (istr D v).reverse :=
      listLt_of_prefix_ne hpre hne
    have hnum_lt := (num_lt_iff_reverse_lt (isNode_failure D (istr D v)) (isNode_istr D v)).mpr
      hrev_lt
    rwa [num_istr] at hnum_lt
  dfs_order a b hab hpb_a := by
    -- `failure(b)` is a suffix of `b`, and `failure(b) < a < b` in revLex,
    -- so `failure(b)` is a strict suffix of `a`, hence a suffix of `failure(a)`.
    set fb := failure D (istr D b)
    have hfb_node : IsNode D fb := isNode_failure D (istr D b)
    have hfb_suf_b : fb <:+ istr D b := failure_suffix D (istr D b)
    have hfb_lt_a : listLt fb.reverse (istr D a).reverse := by
      have := istr_strictMono D (i := num D fb hfb_node) (j := a) hpb_a
      rwa [istr_num] at this
    have ha_lt_b : listLt (istr D a).reverse (istr D b).reverse := istr_strictMono D hab
    have hfb_suf_a : fb <:+ istr D a :=
      suffix_of_revLex_between hfb_suf_b (revLexLe_of_listLt hfb_lt_a) (revLexLe_of_listLt ha_lt_b)
    have hfb_ne_a : fb ≠ istr D a := fun h => by
      rw [h] at hfb_lt_a; exact listLt_irrefl _ hfb_lt_a
    have hfb_len_lt : fb.length < (istr D a).length := by
      have hle := hfb_suf_a.length_le
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact absurd (hfb_suf_a.eq_of_length heq) hfb_ne_a
      · exact hlt
    have ha_ne : istr D a ≠ [] := fun h => by rw [h] at hfb_len_lt; simp at hfb_len_lt
    have hfa_max :=
      (eq_failure_iff (P := D) (u := istr D a) (v := failure D (istr D a)) ha_ne).mp rfl
    have hfb_le_fa_len : fb.length ≤ (failure D (istr D a)).length :=
      hfa_max.2.2.2 fb hfb_suf_a hfb_len_lt hfb_node
    have hfb_suf_fa : fb <:+ failure D (istr D a) :=
      List.suffix_of_suffix_length_le hfb_suf_a hfa_max.1 hfb_le_fa_len
    by_cases heq : fb = failure D (istr D a)
    · have : num D fb hfb_node = num D (failure D (istr D a)) (isNode_failure D (istr D a)) := by
        apply istr_injective D; simp [istr_num, heq]
      exact le_of_eq (congrArg Fin.val this)
    · have hpre : fb.reverse <+: (failure D (istr D a)).reverse :=
        List.reverse_prefix.mpr (by simpa using hfb_suf_fa)
      have hne_rev : fb.reverse ≠ (failure D (istr D a)).reverse :=
        fun h => heq (List.reverse_injective h)
      exact le_of_lt ((num_lt_iff_reverse_lt hfb_node (isNode_failure D (istr D a))).mpr
        (listLt_of_prefix_ne hpre hne_rev))

/-- Explicit parent formula for `failureTree D`. -/
theorem failureTree_parent (D : List (List (Fin σ))) (v : Fin (trieEdgeCount D + 1)) :
    (failureTree D).parent v = num D (failure D (istr D v)) (isNode_failure D (istr D v)) := by
  unfold failureTree; rfl

/-- Report link `report(u)` (`main.tex:121`): longest proper suffix of `u` belonging to `D`,
or `[]` if no proper suffix of `u` belongs to `D`. -/
def reportLink (D : List (List (Fin σ))) (u : List (Fin σ)) : List (Fin σ) :=
  match output D (failure D u) with
  | [] => []
  | p :: _ => p

theorem isNode_reportLink (D : List (List (Fin σ))) (u : List (Fin σ)) :
    IsNode D (reportLink D u) := by
  unfold reportLink
  cases h : output D (failure D u) with
  | nil => exact isNode_nil D
  | cons p ps =>
    have hmem : p ∈ output D (failure D u) := by rw [h]; exact List.mem_cons_self
    exact isNode_of_mem (mem_output_iff.mp hmem).2.1

theorem reportLink_nil (D : List (List (Fin σ))) : reportLink D [] = [] := by
  simp [reportLink]

theorem reportLink_suffix (D : List (List (Fin σ))) (u : List (Fin σ)) :
    reportLink D u <:+ u := by
  unfold reportLink
  cases h : output D (failure D u) with
  | nil => exact List.nil_suffix
  | cons p ps =>
    have hmem : p ∈ output D (failure D u) := by rw [h]; exact List.mem_cons_self
    exact (mem_output_iff.mp hmem).2.2.trans (failure_suffix D u)

theorem length_reportLink_lt (D : List (List (Fin σ))) {u : List (Fin σ)} (hu : u ≠ []) :
    (reportLink D u).length < u.length := by
  unfold reportLink
  cases h : output D (failure D u) with
  | nil => exact List.length_pos_iff.mpr hu
  | cons p ps =>
    have hmem : p ∈ output D (failure D u) := by rw [h]; exact List.mem_cons_self
    exact lt_of_le_of_lt (mem_output_iff.mp hmem).2.2.length_le (length_failure_lt D hu)

theorem reportLink_mem_or_nil (D : List (List (Fin σ))) (u : List (Fin σ)) :
    reportLink D u = [] ∨ reportLink D u ∈ D := by
  unfold reportLink
  cases h : output D (failure D u) with
  | nil => exact Or.inl rfl
  | cons p ps =>
    have hmem : p ∈ output D (failure D u) := by rw [h]; exact List.mem_cons_self
    exact Or.inr (mem_output_iff.mp hmem).2.1

theorem length_le_reportLink {D : List (List (Fin σ))} {u p : List (Fin σ)}
    (hu : u ≠ []) (hp_ne : p ≠ []) (hpD : p ∈ D) (hpu : p <:+ u)
    (hlt : p.length < u.length) :
    p.length ≤ (reportLink D u).length := by
  have hp_fail : p <:+ failure D u := by
    have hfa := (eq_failure_iff (P := D) (u := u) (v := failure D u) hu).mp rfl
    have hle := hfa.2.2.2 p hpu hlt (isNode_of_mem hpD)
    exact List.suffix_of_suffix_length_le hpu hfa.1 hle
  have hp_out : p ∈ output D (failure D u) := mem_output_iff.mpr ⟨hp_ne, hpD, hp_fail⟩
  unfold reportLink
  cases h : output D (failure D u) with
  | nil => rw [h] at hp_out; exact False.elim (List.not_mem_nil hp_out)
  | cons q qs =>
    rw [h] at hp_out
    rcases List.mem_cons.mp hp_out with rfl | hqs
    · exact le_rfl
    · have hpw := pairwise_length_gt_output D (failure D u)
      rw [h, List.pairwise_cons] at hpw
      exact le_of_lt (hpw.1 p hqs)

/-- Report-link tree `R(D)` (`main.tex:185`): `parent(v) = num(report(istr(v)))`,
with Belazzougui numbering `num` as a DFS preorder. -/
def reportTree (D : List (List (Fin σ))) : RootedTreeDFS (trieEdgeCount D) where
  parent v := num D (reportLink D (istr D v)) (isNode_reportLink D (istr D v))
  parent_zero := num_eq_zero_of_eq_nil D _ (by rw [istr_zero, reportLink_nil])
  parent_lt v hv := by
    have hv_ne : istr D v ≠ [] := by
      intro hnil
      have hv0 : v = 0 := istr_injective D (by rw [hnil, istr_zero])
      rw [hv0] at hv; exact lt_irrefl 0 hv
    have hsuf := reportLink_suffix D (istr D v)
    have hlt_len := length_reportLink_lt D hv_ne
    have hne : (reportLink D (istr D v)).reverse ≠ (istr D v).reverse := fun h => by
      have := congrArg List.length h; simp at this; omega
    have hpre : (reportLink D (istr D v)).reverse <+: (istr D v).reverse :=
      List.reverse_prefix.mpr (by simpa using hsuf)
    have hnum_lt := (num_lt_iff_reverse_lt (isNode_reportLink D (istr D v)) (isNode_istr D v)).mpr
      (listLt_of_prefix_ne hpre hne)
    rwa [num_istr] at hnum_lt
  dfs_order a b hab hpb_a := by
    set rb := reportLink D (istr D b)
    have hrb_node : IsNode D rb := isNode_reportLink D (istr D b)
    have hrb_suf_b : rb <:+ istr D b := reportLink_suffix D (istr D b)
    have hrb_lt_a : listLt rb.reverse (istr D a).reverse := by
      have := istr_strictMono D (i := num D rb hrb_node) (j := a) hpb_a
      rwa [istr_num] at this
    have ha_lt_b : listLt (istr D a).reverse (istr D b).reverse := istr_strictMono D hab
    have hrb_suf_a : rb <:+ istr D a :=
      suffix_of_revLex_between hrb_suf_b (revLexLe_of_listLt hrb_lt_a) (revLexLe_of_listLt ha_lt_b)
    have hrb_ne_a : rb ≠ istr D a := fun h => by
      rw [h] at hrb_lt_a; exact listLt_irrefl _ hrb_lt_a
    have hrb_len_lt : rb.length < (istr D a).length := by
      rcases eq_or_lt_of_le hrb_suf_a.length_le with heq | hlt
      · exact absurd (hrb_suf_a.eq_of_length heq) hrb_ne_a
      · exact hlt
    have ha_ne : istr D a ≠ [] := fun h => by rw [h] at hrb_len_lt; simp at hrb_len_lt
    by_cases hrb_nil : rb = []
    · have h0 : num D rb hrb_node = 0 := by
        apply istr_injective D; rw [istr_num, istr_zero, hrb_nil]
      rw [h0]; exact Nat.zero_le _
    · have hrb_D : rb ∈ D := (reportLink_mem_or_nil D (istr D b)).resolve_left hrb_nil
      have hle_ra : rb.length ≤ (reportLink D (istr D a)).length :=
        length_le_reportLink ha_ne hrb_nil hrb_D hrb_suf_a hrb_len_lt
      have hrb_suf_ra : rb <:+ reportLink D (istr D a) :=
        List.suffix_of_suffix_length_le hrb_suf_a (reportLink_suffix D (istr D a)) hle_ra
      by_cases heq : rb = reportLink D (istr D a)
      · have : num D rb hrb_node =
            num D (reportLink D (istr D a)) (isNode_reportLink D (istr D a)) := by
          apply istr_injective D; simp [istr_num, heq]
        exact le_of_eq (congrArg Fin.val this)
      · have hpre : rb.reverse <+: (reportLink D (istr D a)).reverse :=
          List.reverse_prefix.mpr (by simpa using hrb_suf_ra)
        have hne_rev : rb.reverse ≠ (reportLink D (istr D a)).reverse :=
          fun h => heq (List.reverse_injective h)
        exact le_of_lt ((num_lt_iff_reverse_lt hrb_node (isNode_reportLink D (istr D a))).mpr
          (listLt_of_prefix_ne hpre hne_rev))

/-- Explicit parent formula for `reportTree D`. -/
theorem reportTree_parent (D : List (List (Fin σ))) (v : Fin (trieEdgeCount D + 1)) :
    (reportTree D).parent v =
      num D (reportLink D (istr D v)) (isNode_reportLink D (istr D v)) := by
  unfold reportTree; rfl

/-- The report-link tree has at most `d = D.length` internal vertices (`main.tex:185`). -/
theorem reportTree_internalVertices_card_le (D : List (List (Fin σ))) :
    (reportTree D).internalVertices.card ≤ D.length := by
  by_cases hD : D = []
  · subst hD
    have hm0 : trieEdgeCount ([] : List (List (Fin σ))) = 0 := trieEdgeCount_nil
    have hempty : (reportTree ([] : List (List (Fin σ)))).internalVertices = ∅ := by
      ext u
      simp only [RootedTreeDFS.internalVertices, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists]
      intro v ⟨hv, _⟩
      have := v.isLt; omega
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  · -- Pick a maximum-length pattern `pMax ∈ D`. It cannot be a proper suffix of any trie node,
    -- because every trie node is a prefix of some pattern in `D` (hence length ≤ pMax.length).
    have hD_ne : D.toFinset.Nonempty := by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil D hD
      exact ⟨p, List.mem_toFinset.mpr hp⟩
    obtain ⟨pMax, hpMax_mem, hpMax_ge⟩ := Finset.exists_max_image D.toFinset List.length hD_ne
    have hpMax_D : pMax ∈ D := List.mem_toFinset.mp hpMax_mem
    have hpMax_node : IsNode D pMax := isNode_of_mem hpMax_D
    let vMax : Fin (trieEdgeCount D + 1) := num D pMax hpMax_node
    -- Every internal vertex of `reportTree D` maps to either `[]` or some `p ∈ D \ {pMax}`!
    have hsub : (reportTree D).internalVertices ⊆
        insert 0 ((D.toFinset.erase pMax).attach.image fun p =>
          num D p.val (isNode_of_mem (List.mem_toFinset.mp (Finset.mem_of_mem_erase p.2)))) := by
      intro u hu
      simp only [RootedTreeDFS.internalVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨v, hv_pos, hv_eq⟩ := hu
      have hv_ne : istr D v ≠ [] := by
        intro hnil
        have hv0 : v = 0 := istr_injective D (by rw [hnil, istr_zero])
        rw [hv0] at hv_pos; exact lt_irrefl 0 hv_pos
      have hu_eq : istr D u = reportLink D (istr D v) := by
        rw [← hv_eq]; exact istr_num D _
      rcases reportLink_mem_or_nil D (istr D v) with hnil | hmemD
      · rw [hnil] at hu_eq
        have hu0 : u = 0 := istr_injective D (by rw [hu_eq, istr_zero])
        exact Finset.mem_insert_self _ _ |> (hu0 ▸ ·)
      · have hne_max : istr D u ≠ pMax := by
          intro heq
          have hlt := length_reportLink_lt D hv_ne
          rw [← hu_eq, heq] at hlt
          -- Yet `istr D v` is a trie node, so `|istr D v| ≤ |pMax|`
          have hle : (istr D v).length ≤ pMax.length := by
            rcases isNode_istr D v with h0 | ⟨q, hqD, hpre⟩
            · exact absurd h0 hv_ne
            · exact hpre.length_le.trans (hpMax_ge q (List.mem_toFinset.mpr hqD))
          omega
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
        refine ⟨⟨istr D u, Finset.mem_erase.mpr ⟨hne_max, List.mem_toFinset.mpr (hu_eq ▸ hmemD)⟩⟩,
          Finset.mem_attach _ _, ?_⟩
        exact num_istr D u
    calc (reportTree D).internalVertices.card
        ≤ (insert (0 : Fin (trieEdgeCount D + 1))
            ((D.toFinset.erase pMax).attach.image fun p =>
              num D p.val (isNode_of_mem (List.mem_toFinset.mp
                (Finset.mem_of_mem_erase p.2))))).card := Finset.card_le_card hsub
      _ ≤ 1 + ((D.toFinset.erase pMax).attach.image fun p =>
            num D p.val (isNode_of_mem (List.mem_toFinset.mp
              (Finset.mem_of_mem_erase p.2)))).card := by
          have := Finset.card_insert_le (0 : Fin (trieEdgeCount D + 1))
            ((D.toFinset.erase pMax).attach.image fun p =>
              num D p.val (isNode_of_mem (List.mem_toFinset.mp
                (Finset.mem_of_mem_erase p.2))))
          omega
      _ ≤ 1 + (D.toFinset.erase pMax).card := by
          have h1 := Finset.card_image_le (s := (D.toFinset.erase pMax).attach)
            (f := fun p => num D p.val (isNode_of_mem (List.mem_toFinset.mp
              (Finset.mem_of_mem_erase p.2))))
          rw [Finset.card_attach] at h1
          omega
      _ = D.toFinset.card := by
          rw [Finset.card_erase_of_mem hpMax_mem]
          have := Finset.card_pos.mpr hD_ne; omega
      _ ≤ D.length := List.toFinset_card_le D

end TrieEntropyAndTrees

end Papers.arxiv_1811_01248
