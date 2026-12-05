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

public import Papers.arxiv_1811_01248.TrieEntropyAndTrees
public import Papers.arxiv_1811_01248.RamBitArena
public import Papers.arxiv_1811_01248.SuccinctBitVectorDenseEnc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Specification of the `t`-Dense Aho–Corasick Automaton (Lemma 7)

This module establishes the pure mathematical backbone of Lemma 7 (`lemma:kdense_aho`,
`main.tex:252-304`) and the `t`-dense subset construction (`main.tex:249, 343`) of Dmitry
Kosolobov and Nikita Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`):

* `IsTDense D t W` and `exists_tDense_subset` constructing a `t`-dense subset `W` of size
  `|W| ≤ ⌈(m + 1) / t⌉` (`main.tex:249, 343`).
* `flagBit D` and exact equivalence between report-tree parent chains `reportChain D v` and
  `Cslib.Algorithms.Lean.AhoCorasick.output D (istr D v)`, together with `occurrencesAsNums D T`.
* Exact `partialRankVal` / `selPos` bridges for `trans` and `parent_edge` on `bitArrayB D`.
* Exact invariance lemmas proving the optimality invariant
  `(longestNodeSuffix D (T.take (i_max + 1))).length ≤ i_max + 1 - (i - (istr D v).length)`
  across transitions, `t`-dense backtracking, failure links, and root skips (`main.tex:297`).

## Main definitions

* `Papers.arxiv_1811_01248.IsTDense`: `t`-dense trie vertex subset (`main.tex:249`).
* `Papers.arxiv_1811_01248.flagBit`: pattern-membership bit array `flag[0..m]` (`main.tex:169`).
* `Papers.arxiv_1811_01248.reportChain`: list of pattern vertex numbers reported at vertex `v`.
* `Papers.arxiv_1811_01248.occurrencesAsNums`: canonical `(endPos, num(y))` encoding of
  `Cslib.Algorithms.Lean.AhoCorasick.occurrences D T`.

## Main results

* `Papers.arxiv_1811_01248.exists_tDense_subset`: existence of a `t`-dense subset `W` with
  `W.card ≤ (trieEdgeCount D + t) / t`.
* `Papers.arxiv_1811_01248.reportChain_map_istr`: exact 1-to-1 match with
  `Cslib.Algorithms.Lean.AhoCorasick.output`.
* `Papers.arxiv_1811_01248.kdense_step_failure_bound`: core `t`-dense optimality invariant step.
-/

public section

namespace Papers.arxiv_1811_01248

open Finset Cslib.Algorithms.Lean.AhoCorasick

/-! ## `t`-dense subsets (`main.tex:249, 343`) -/

/-- A subset `W` of trie vertices is `t`-dense in `T(D)` if every vertex `v ∉ W` has a trie
ancestor `p ∈ W` at trie distance strictly less than `t` edges (`main.tex:249`). -/
@[expose]
def IsTDense {σ : ℕ} (D : List (List (Fin σ))) (t : ℕ)
    (W : Finset (Fin (trieEdgeCount D + 1))) : Prop :=
  ∀ v : Fin (trieEdgeCount D + 1), v ∉ W →
    ∃ p ∈ W, istr D p <+: istr D v ∧ (istr D v).length - (istr D p).length < t

/-- Every `t`-dense subset automatically contains the root `0` (`main.tex:249`). -/
theorem IsTDense.zero_mem {σ : ℕ} {D : List (List (Fin σ))} {t : ℕ}
    {W : Finset (Fin (trieEdgeCount D + 1))} (hW : IsTDense D t W) :
    (0 : Fin (trieEdgeCount D + 1)) ∈ W := by
  by_contra h0
  obtain ⟨p, hpW, hpre, _⟩ := hW 0 h0
  rw [istr_zero] at hpre
  have hp_nil : istr D p = [] := List.prefix_nil.mp hpre
  have hp0 : p = 0 := istr_injective D (by rw [hp_nil, istr_zero])
  exact h0 (hp0 ▸ hpW)

/-- Every trie vertex string has length at most `trieEdgeCount D`. -/
theorem istr_length_le_trieEdgeCount {σ : ℕ} (D : List (List (Fin σ)))
    (v : Fin (trieEdgeCount D + 1)) : (istr D v).length ≤ trieEdgeCount D := by
  have hsub : ((Finset.range ((istr D v).length + 1)).image fun k => (istr D v).take k) ⊆
      trieNodes D := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
    exact mem_trieNodes_iff.mpr ((isNode_istr D v).of_prefix (List.take_prefix k _))
  have hinj : Set.InjOn (fun k => (istr D v).take k)
      (Finset.range ((istr D v).length + 1) : Set ℕ) := by
    intro a ha b hb heq
    have ha' : a ≤ (istr D v).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hb' : b ≤ (istr D v).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hlen := congrArg List.length heq
    simp only [List.length_take, min_eq_left ha', min_eq_left hb'] at hlen
    exact hlen
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, card_trieNodes_eq_succ] at hcard
  omega

/-- Construction of a small `t`-dense subset (`main.tex:343`): for every `1 ≤ t`, there exists
a `t`-dense subset `W` containing the root with `|W| ≤ ⌈(m + 1) / t⌉ = (m + t) / t`. -/
theorem exists_tDense_subset {σ : ℕ} (D : List (List (Fin σ))) {t : ℕ} (ht : 1 ≤ t) :
    ∃ W : Finset (Fin (trieEdgeCount D + 1)),
      IsTDense D t W ∧ (0 : Fin (trieEdgeCount D + 1)) ∈ W ∧
      W.card ≤ (trieEdgeCount D + t) / t := by
  let m := trieEdgeCount D
  let nonRoot : Finset (Fin (m + 1)) := Finset.univ.filter fun v : Fin (m + 1) => 0 < v.val
  let F : ℕ → Finset (Fin (m + 1)) := fun r =>
    nonRoot.filter fun v => (istr D v).length % t = r
  have hcard_nr : nonRoot.card = m := by
    have heq : nonRoot = Finset.univ.erase (0 : Fin (m + 1)) := by
      ext v
      simp only [nonRoot, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
        ne_eq, Fin.ext_iff, Fin.val_zero]
      omega
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hpart : (Finset.range t).biUnion F = nonRoot := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_range, F, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hnr, _⟩; exact hnr
    · intro hnr; exact ⟨(istr D v).length % t, Nat.mod_lt _ ht, hnr, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range t : Set ℕ) F := by
    intro r₁ _ r₂ _ hne
    change Disjoint (F r₁) (F r₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := (Finset.mem_filter.mp hv₁).2
    have h2 := (Finset.mem_filter.mp hv₂).2
    exact hne (h1.symm.trans h2)
  have hsum : ∑ r ∈ Finset.range t, (F r).card = m := by
    rw [← Finset.card_biUnion hdisj, hpart, hcard_nr]
  have hex : ∃ j ∈ Finset.range t, (F j).card ≤ m / t := by
    by_contra hall
    push Not at hall
    have hge : ∑ r ∈ Finset.range t, (m / t + 1) ≤ ∑ r ∈ Finset.range t, (F r).card :=
      Finset.sum_le_sum fun r hr => hall r hr
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hsum, Nat.mul_add, Nat.mul_one] at hge
    have hdm := Nat.div_add_mod m t
    have hmd := Nat.mod_lt m ht
    omega
  obtain ⟨j, hj, hj_le⟩ := hex
  have hj_lt : j < t := Finset.mem_range.mp hj
  refine ⟨insert 0 (F j), ?_, Finset.mem_insert_self _ _, ?_⟩
  · intro v hv
    have hv_ne0 : v ≠ 0 := fun h => hv (h ▸ Finset.mem_insert_self _ _)
    have hv_pos : 0 < v.val := Nat.pos_of_ne_zero fun h => hv_ne0 (Fin.ext h)
    set h := (istr D v).length
    by_cases hlt : h < t
    · refine ⟨0, Finset.mem_insert_self _ _, ?_, ?_⟩
      · rw [istr_zero]; exact List.nil_prefix
      · rw [istr_zero, List.length_nil]; omega
    · have hmod_ne : h % t ≠ j := fun hmod =>
        hv (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_pos⟩, hmod⟩))
      let d := if j ≤ h % t then h % t - j else h % t + t - j
      have hmt : h % t < t := Nat.mod_lt h ht
      have hd_pos : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
      have hd_lt : d < t := by dsimp [d]; split_ifs <;> omega
      have hd_le : d ≤ h := by omega
      let ps := (istr D v).take (h - d)
      have hps_pre : ps <+: istr D v := List.take_prefix _ _
      have hps_node : IsNode D ps := (isNode_istr D v).of_prefix hps_pre
      have hps_len : ps.length = h - d := by simp [ps, h]
      let p := num D ps hps_node
      have hp_str : istr D p = ps := istr_num D hps_node
      have hmod_p : (h - d) % t = j := by
        have hdm := Nat.div_add_mod h t
        dsimp [d] at hd_le ⊢
        split_ifs with hjle
        · have h1 : h - (h % t - j) = t * (h / t) + j := by omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
        · have hdiv_pos : 1 ≤ h / t := Nat.div_pos (by omega) ht
          have h1 : h - (h % t + t - j) = t * (h / t - 1) + j := by
            have hmul : t * (h / t - 1) + t = t * (h / t) := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one]
              have : t ≤ t * (h / t) := Nat.le_mul_of_pos_right t hdiv_pos
              omega
            omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
      have hp_mem : p ∈ insert 0 (F j) := by
        by_cases hp0 : p.val = 0
        · exact (Fin.ext hp0 : p = 0) ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hp0⟩, by
              rw [hp_str, hps_len]; exact hmod_p⟩)
      refine ⟨p, hp_mem, by rwa [hp_str], ?_⟩
      rw [hp_str, hps_len]; omega
  · have hcard := Finset.card_insert_le (0 : Fin (m + 1)) (F j)
    have hdiv : (m + t) / t = m / t + 1 := Nat.add_div_right m ht
    change (insert 0 (F j)).card ≤ (m + t) / t
    omega

/-! ## `flagBit`, `reportChain`, and `occurrencesAsNums` -/

/-- Pattern-membership bit array `flag[0..m]`: `flag[v] = 1` iff `v` is a non-root vertex with
`istr D v ∈ D` (`main.tex:169`). -/
def flagBit {σ : ℕ} (D : List (List (Fin σ))) : Fin (trieEdgeCount D + 1) → Bool :=
  fun v => decide (0 < v.val ∧ istr D v ∈ D)

theorem flagBit_zero {σ : ℕ} (D : List (List (Fin σ))) : flagBit D 0 = false := by
  simp [flagBit]

theorem flagBit_eq_true_iff {σ : ℕ} (D : List (List (Fin σ))) (v : Fin (trieEdgeCount D + 1)) :
    flagBit D v = true ↔ 0 < v.val ∧ istr D v ∈ D := by
  simp [flagBit]

/-- The number of `1`s in `flagBit D` is at most `d = D.length` (`main.tex:176`). -/
theorem popcount_flagBit_le {σ : ℕ} (D : List (List (Fin σ))) :
    popcount (flagBit D) ≤ D.length := by
  rw [popcount_eq_card_filter]
  let S := Finset.univ.filter fun v : Fin (trieEdgeCount D + 1) => flagBit D v = true
  have hsub : S.image (istr D) ⊆ D.toFinset := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    have hv' := (flagBit_eq_true_iff D v).mp (Finset.mem_filter.mp hv).2
    exact List.mem_toFinset.mpr hv'.2
  have hinj : Set.InjOn (istr D) (S : Set (Fin (trieEdgeCount D + 1))) :=
    fun _ _ _ _ h => istr_injective D h
  calc S.card = (S.image (istr D)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ D.toFinset.card := Finset.card_le_card hsub
    _ ≤ D.length := List.toFinset_card_le D

/-- Vertex-number chain traversed by following `reportTree D` parent pointers from `v`. -/
def reportChain {σ : ℕ} (D : List (List (Fin σ))) (v : Fin (trieEdgeCount D + 1)) :
    List (Fin (trieEdgeCount D + 1)) :=
  if _hv : 0 < v.val then
    (if flagBit D v then [v] else []) ++ reportChain D ((reportTree D).parent v)
  else []
termination_by v.val
decreasing_by exact (reportTree D).parent_lt v _hv

theorem reportChain_zero {σ : ℕ} (D : List (List (Fin σ))) :
    reportChain D 0 = [] := by
  rw [reportChain]; simp

theorem reportChain_pos {σ : ℕ} (D : List (List (Fin σ))) {v : Fin (trieEdgeCount D + 1)}
    (hv : 0 < v.val) :
    reportChain D v =
      (if flagBit D v then [v] else []) ++ reportChain D ((reportTree D).parent v) := by
  rw [reportChain]; simp [hv]

/-- Every nonzero vertex reached via `(reportTree D).parent` has `flagBit = true`. -/
theorem flagBit_reportTree_parent {σ : ℕ} (D : List (List (Fin σ)))
    (v : Fin (trieEdgeCount D + 1)) (hp : 0 < ((reportTree D).parent v).val) :
    flagBit D ((reportTree D).parent v) = true := by
  rw [flagBit_eq_true_iff]
  refine ⟨hp, ?_⟩
  rw [reportTree_parent, istr_num]
  rcases reportLink_mem_or_nil D (istr D v) with hnil | hmem
  · exfalso
    have h0 : (reportTree D).parent v = 0 := by
      rw [reportTree_parent]; exact num_eq_zero_of_eq_nil D _ hnil
    rw [h0] at hp; exact lt_irrefl 0 hp
  · exact hmem

private theorem eq_of_pairwise_length_gt_of_mem_iff {α : Type*} :
    ∀ {l₁ l₂ : List (List α)},
      l₁.Pairwise (fun x y => y.length < x.length) →
      l₂.Pairwise (fun x y => y.length < x.length) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
  | a :: as, b :: bs, hp1, hp2, hmem => by
    rw [List.pairwise_cons] at hp1 hp2
    have hab : a = b := by
      have ha2 : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
      have hb1 : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
      rcases List.mem_cons.mp ha2 with rfl | habs
      · rfl
      · rcases List.mem_cons.mp hb1 with rfl | hbas
        · rfl
        · have h1 := hp2.1 a habs
          have h2 := hp1.1 b hbas
          omega
    subst hab
    congr 1
    refine eq_of_pairwise_length_gt_of_mem_iff hp1.2 hp2.2 fun x => ?_
    constructor
    · intro hx
      have hlt : x.length < a.length := hp1.1 x hx
      rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hxb
      · exact absurd hlt (lt_irrefl _)
      · exact hxb
    · intro hx
      have hlt : x.length < a.length := hp2.1 x hx
      rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxa
      · exact absurd hlt (lt_irrefl _)
      · exact hxa

/-- Exact equivalence between `reportChain D v` and `Cslib.Algorithms.Lean.AhoCorasick.output`. -/
theorem reportChain_map_istr {σ : ℕ} (D : List (List (Fin σ)))
    (v : Fin (trieEdgeCount D + 1)) :
    (reportChain D v).map (istr D) = output D (istr D v) := by
  suffices ∀ n (v : Fin (trieEdgeCount D + 1)), v.val ≤ n →
      (reportChain D v).map (istr D) = output D (istr D v) from this v.val v le_rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hv0; rw [reportChain_zero, istr_zero, output_nil]; rfl
  | succ n ih =>
    intro v hv
    by_cases hv0 : v.val = 0
    · have hve : v = 0 := Fin.ext hv0
      subst hve; rw [reportChain_zero, istr_zero, output_nil]; rfl
    · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero hv0
      have hv_ne : istr D v ≠ [] := fun hnil => by
        have h0 : v = 0 := istr_injective D (hnil.trans (istr_zero D).symm)
        exact hv0 (congrArg Fin.val h0)
      have hpar_lt := (reportTree D).parent_lt v hv_pos
      rw [reportChain_pos D hv_pos, List.map_append, ih ((reportTree D).parent v) (by omega),
        reportTree_parent, istr_num]
      set r := reportLink D (istr D v)
      have hpw_r := pairwise_length_gt_output D r
      have hpw_lhs : ((if flagBit D v then [v] else []).map (istr D) ++ output D r).Pairwise
          (fun x y => y.length < x.length) := by
        cases hf : flagBit D v
        · simpa using hpw_r
        · simp only [↓reduceIte, List.map_cons, List.map_nil, List.singleton_append,
            List.pairwise_cons]
          refine ⟨fun y hy => ?_, hpw_r⟩
          have hy_spec := (mem_output_iff (P := D)).mp hy
          exact lt_of_le_of_lt hy_spec.2.2.length_le (length_reportLink_lt D hv_ne)
      refine eq_of_pairwise_length_gt_of_mem_iff hpw_lhs (pairwise_length_gt_output D (istr D v))
        fun y => ?_
      rw [List.mem_append, mem_output_iff, mem_output_iff]
      constructor
      · rintro (hyv | ⟨hy_ne, hyD, hy_suf⟩)
        · cases hf : flagBit D v
          · simp [hf] at hyv
          · simp only [hf, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hyv
            subst hyv
            exact ⟨hv_ne, ((flagBit_eq_true_iff D v).mp hf).2, List.suffix_refl _⟩
        · exact ⟨hy_ne, hyD, hy_suf.trans (reportLink_suffix D (istr D v))⟩
      · rintro ⟨hy_ne, hyD, hy_suf⟩
        by_cases hy_eq : y = istr D v
        · subst hy_eq
          have hft : flagBit D v = true := (flagBit_eq_true_iff D v).mpr ⟨hv_pos, hyD⟩
          exact Or.inl (by simp [hft])
        · right
          have hy_lt : y.length < (istr D v).length := by
            rcases eq_or_lt_of_le hy_suf.length_le with heq | hlt
            · exact absurd (hy_suf.eq_of_length heq) hy_eq
            · exact hlt
          have hle := length_le_reportLink hv_ne hy_ne hyD hy_suf hy_lt
          exact ⟨hy_ne, hyD,
            List.suffix_of_suffix_length_le hy_suf (reportLink_suffix D (istr D v)) hle⟩

/-- Canonical `(endPos, num(y))` encoding of `Cslib.Algorithms.Lean.AhoCorasick.occurrences D T`
in `List (ℕ × ℕ)`, matching the output stream of `RamState.output`. -/
def occurrencesAsNums {σ : ℕ} (D : List (List (Fin σ))) (T : List (Fin σ)) : List (ℕ × ℕ) :=
  (occurrences D T).map fun p => (p.1, if h : IsNode D p.2 then (num D p.2 h).val else 0)

theorem occurrencesAsNums_nil {σ : ℕ} (D : List (List (Fin σ))) :
    occurrencesAsNums D [] = [] := by
  simp [occurrencesAsNums, occurrences_nil]

theorem length_occurrencesAsNums {σ : ℕ} (D : List (List (Fin σ))) (T : List (Fin σ)) :
    (occurrencesAsNums D T).length = (occurrences D T).length := by
  simp [occurrencesAsNums]

theorem occurrencesAsNums_append_singleton {σ : ℕ} (D : List (List (Fin σ)))
    (w : List (Fin σ)) (a : Fin σ) :
    occurrencesAsNums D (w ++ [a]) =
      occurrencesAsNums D w ++
        (reportChain D (num D (longestNodeSuffix D (w ++ [a]))
          (isNode_longestNodeSuffix D (w ++ [a])))).map fun u => (w.length + 1, u.val) := by
  unfold occurrencesAsNums
  rw [occurrences_append_singleton, List.map_append]
  congr 1
  set v := num D (longestNodeSuffix D (w ++ [a])) (isNode_longestNodeSuffix D (w ++ [a]))
  have hout : output D (w ++ [a]) = (reportChain D v).map (istr D) := by
    rw [reportChain_map_istr, istr_num, output_longestNodeSuffix]
  rw [hout, List.map_map, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  simp only [Function.comp_apply, isNode_istr, ↓reduceDIte, num_istr]

/-- Lossless decoding of `occurrencesAsNums D T` back to
`Cslib.Algorithms.Lean.AhoCorasick.occurrences D T`. -/
theorem occurrencesAsNums_decode {σ : ℕ} (D : List (List (Fin σ))) (T : List (Fin σ)) :
    (occurrencesAsNums D T).map (fun p =>
      (p.1, if h : p.2 < trieEdgeCount D + 1 then istr D ⟨p.2, h⟩ else [])) =
      occurrences D T := by
  unfold occurrencesAsNums
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (occurrences D T)]
  refine List.map_congr_left fun p hp => ?_
  have hocc := (mem_occurrences_iff (P := D)).mp hp
  have hnode : IsNode D p.2 := isNode_of_mem hocc.2.2.1
  simp only [Function.comp_apply, id_eq, hnode, ↓reduceDIte, Fin.isLt, Fin.eta, istr_num]

/-! ## `trans` and `parent_edge` bridges on `bitArrayB D` -/

/-- Exact `partialRankVal` characterization of trie transitions on `bitArrayB D`
(`main.tex:169`). -/
theorem partialRankVal_bitArrayB_trans {σ : ℕ} (D : List (List (Fin σ)))
    (v : Fin (trieEdgeCount D + 1)) (c : Fin σ) :
    let m1 := trieEdgeCount D + 1
    let idx : Fin (σ * m1) := ⟨c.val * m1 + v.val, by
      have h1 : (c.val + 1) * m1 ≤ σ * m1 := Nat.mul_le_mul_right _ c.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
    (∀ h : IsNode D (istr D v ++ [c]),
      partialRankVal (bitArrayB D) idx = (num D (istr D v ++ [c]) h).val ∧
      0 < (num D (istr D v ++ [c]) h).val) ∧
    (¬ IsNode D (istr D v ++ [c]) → partialRankVal (bitArrayB D) idx = 0) := by
  intro m1 idx
  constructor
  · intro h
    have hpr := partialRank1_bitArrayB_eq_num D v c h
    have hspec := (partialRankVal_eq_iff (bitArrayB D) idx (num D (istr D v ++ [c]) h).val).1.mp
      hpr
    exact ⟨hspec.2, Nat.pos_of_ne_zero hspec.1⟩
  · intro hnot
    have hfalse : bitArrayB D idx = false := by
      rw [bitArrayB_apply D c v]
      exact Bool.eq_false_iff.mpr fun ht => hnot ((bitArrayChar_eq_true_iff D c v).mp ht)
    exact (partialRankVal_eq_iff (bitArrayB D) idx 0).2.mp
      (by rw [partialRank1_apply]; simp [hfalse])

/-- Exact `selPos` characterization of `parent_edge` on `bitArrayB D` (`main.tex:295`). -/
theorem selPos_bitArrayB_parent_edge {σ : ℕ} (D : List (List (Fin σ)))
    {v : Fin (trieEdgeCount D + 1)} (hv : 0 < v.val) :
    let m1 := trieEdgeCount D + 1
    let x := selPos (bitArrayB D) v.val
    x < σ * m1 ∧
    ∃ (hp : x % m1 < m1) (hc : x / m1 < σ),
      istr D v = istr D ⟨x % m1, hp⟩ ++ [⟨x / m1, hc⟩] := by
  intro m1 x
  have hv_ne : istr D v ≠ [] := fun hnil => by
    have : v = 0 := istr_injective D (by rw [hnil, istr_zero])
    rw [this] at hv; exact lt_irrefl 0 hv
  rcases List.eq_nil_or_concat (istr D v) with hnil | ⟨p, c, hpc⟩
  · exact absurd hnil hv_ne
  · rw [List.concat_eq_append] at hpc
    have hp_node : IsNode D p := (isNode_istr D v).of_prefix (hpc ▸ List.prefix_append p [c])
    have hpc_node : IsNode D (p ++ [c]) := hpc ▸ isNode_istr D v
    obtain ⟨idx, hsel, hmod, hdiv⟩ := select1_bitArrayB_eq_parent_edge D p hp_node c hpc_node
    have hnum_eq : num D (p ++ [c]) hpc_node = v := by
      apply istr_injective D; rw [istr_num, ← hpc]
    rw [hnum_eq] at hsel
    have hv_le : v.val ≤ popcount (bitArrayB D) := by
      rw [popcount_bitArrayB]; have := v.isLt; omega
    have hsel' := select1_eq_some_selPos (bitArrayB D) hv hv_le
    have hx_eq : x = idx.val := congrArg Fin.val (Option.some.inj (hsel'.symm.trans hsel))
    refine ⟨hx_eq ▸ idx.isLt, Nat.mod_lt _ (Nat.succ_pos _),
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (hx_eq ▸ idx.isLt) (Nat.mul_comm _ _)), ?_⟩
    have hp_eq : (⟨x % m1, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin m1) = num D p hp_node :=
      Fin.ext (by rw [hx_eq]; exact hmod)
    have hc_eq : (⟨x / m1, Nat.div_lt_of_lt_mul
        (lt_of_lt_of_eq (hx_eq ▸ idx.isLt) (Nat.mul_comm _ _))⟩ : Fin σ) = c :=
      Fin.ext (show x / m1 = c.val by rw [hx_eq]; exact hdiv)
    rw [hp_eq, hc_eq, istr_num, hpc]

/-! ## Core `t`-dense optimality invariant lemmas (`main.tex:297`) -/

/-- Whenever `v` reaches `i_max` with `istr D v = longestNodeSuffix D (T.take i_max)`,
the optimality inequality holds for `i_max + 1`. -/
theorem kdense_opt_at_frontier {σ : ℕ} (D : List (List (Fin σ))) (T : List (Fin σ))
    {i_max : ℕ} (hi : i_max < T.length) :
    (longestNodeSuffix D (T.take (i_max + 1))).length ≤
      (longestNodeSuffix D (T.take i_max)).length + 1 := by
  set w := longestNodeSuffix D (T.take (i_max + 1))
  rcases List.eq_nil_or_concat w with hnil | ⟨w', c, hwc⟩
  · simp [hnil]
  · rw [List.concat_eq_append] at hwc
    have hw_node : IsNode D w := isNode_longestNodeSuffix D _
    have hw'_node : IsNode D w' := hw_node.of_prefix (hwc ▸ List.prefix_append w' [c])
    have hw_suf : w <:+ T.take (i_max + 1) := longestNodeSuffix_suffix D _
    have htake : T.take (i_max + 1) = T.take i_max ++ [T[i_max]'hi] :=
      List.take_succ_eq_append_getElem hi
    rw [hwc, htake] at hw_suf
    have hw'_suf : w' <:+ T.take i_max := by
      rcases hw_suf with ⟨pre, hpre⟩
      rw [← List.append_assoc] at hpre
      have h1 := (List.append_inj_left' hpre rfl)
      exact ⟨pre, h1⟩
    have hle := length_le_longestNodeSuffix hw'_node hw'_suf
    rw [hwc, List.length_append, List.length_singleton]; omega

/-- Advancing via `trans(v, T[i])` when `i = i_max` lands on
`longestNodeSuffix D (T.take (i_max + 1))`. -/
theorem kdense_reach_frontier_eq_longest {σ : ℕ} (D : List (List (Fin σ))) (T : List (Fin σ))
    {i_max : ℕ} (_hi : i_max < T.length) {u : List (Fin σ)} (hu_node : IsNode D u)
    (hu_suf : u <:+ T.take (i_max + 1))
    (hopt : (longestNodeSuffix D (T.take (i_max + 1))).length ≤ u.length) :
    u = longestNodeSuffix D (T.take (i_max + 1)) := by
  refine eq_longestNodeSuffix hu_suf hu_node fun x hx_suf hx_node => ?_
  exact (length_le_longestNodeSuffix hx_node hx_suf).trans hopt

/-- When `trans(v, T[i]) = nil` (`i ≤ i_max < |T|`), no trie-node suffix of `T.take (i_max + 1)`
can have length `i_max + 1 - (i - |str(v)|)`. -/
theorem kdense_strict_of_no_trans {σ : ℕ} (D : List (List (Fin σ))) (T : List (Fin σ))
    {i i_max : ℕ} (hi : i ≤ i_max) (him : i_max < T.length)
    {v : List (Fin σ)} (hv_suf : v <:+ T.take i) (hno : ¬ IsNode D (v ++ [T[i]'(by omega)]))
    (hopt : (longestNodeSuffix D (T.take (i_max + 1))).length ≤ i_max + 1 - (i - v.length)) :
    (longestNodeSuffix D (T.take (i_max + 1))).length < i_max + 1 - (i - v.length) := by
  have hv_le : v.length ≤ i := by
    have := hv_suf.length_le; rw [List.length_take, min_eq_left (by omega)] at this; exact this
  refine lt_of_le_of_ne hopt fun heq => ?_
  set w := longestNodeSuffix D (T.take (i_max + 1))
  have hw_suf : w <:+ T.take (i_max + 1) := longestNodeSuffix_suffix D _
  have hw_node : IsNode D w := isNode_longestNodeSuffix D _
  have htake_len : (T.take (i_max + 1)).length = i_max + 1 := by
    rw [List.length_take, min_eq_left (by omega)]
  have hw_eq : w = (T.take (i_max + 1)).drop (i - v.length) := by
    rcases hw_suf with ⟨pre, hpre⟩
    have hpre_len : pre.length = i - v.length := by
      have := congrArg List.length hpre
      rw [List.length_append, htake_len] at this; omega
    rw [← hpre, List.drop_left' hpre_len]
  have hpref_eq : w.take (v.length + 1) = v ++ [T[i]'(by omega)] := by
    have hvi : v = (T.take i).drop (i - v.length) := by
      rcases hv_suf with ⟨pre, hpre⟩
      have hplen : pre.length = i - v.length := by
        have := congrArg List.length hpre
        rw [List.length_append, List.length_take, min_eq_left (by omega)] at this; omega
      rw [← hpre, List.drop_left' hplen]
    apply List.ext_getElem
    · rw [List.length_take, heq, List.length_append, List.length_singleton, min_eq_left (by omega)]
    · intro idx h1 h2
      rw [List.length_append, List.length_singleton] at h2
      rw [List.getElem_take]
      have hgetw : w[idx]'(by omega) = T[i - v.length + idx]'(by omega) := by
        simp only [hw_eq, List.getElem_drop, List.getElem_take]
      rw [hgetw]
      by_cases hlt : idx < v.length
      · rw [List.getElem_append_left hlt]
        have hgetv : v[idx]'hlt = T[i - v.length + idx]'(by omega) := by
          rw [List.getElem_of_eq hvi, List.getElem_drop, List.getElem_take]
        exact hgetv.symm
      · have hidx : idx = v.length := by omega
        subst hidx
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        congr 1; omega
  exact hno (hpref_eq ▸ hw_node.of_prefix (List.take_prefix (v.length + 1) w))

/-- After backtracking from `v` to a non-root ancestor `p` (`p <+: v`, `p ≠ []`,
`i_p = i - (v.length - p.length)`) when `trans(v, T[i]) = nil`, jumping to `failure D p`
preserves the optimality invariant (`main.tex:297`). -/
theorem kdense_step_failure_bound {σ : ℕ} (D : List (List (Fin σ))) (T : List (Fin σ))
    {i i_max : ℕ} (hi : i ≤ i_max) (him : i_max < T.length)
    {v p : List (Fin σ)} (hv_suf : v <:+ T.take i) (hp_pre : p <+: v) (hp_ne : p ≠ [])
    (hno : ¬ IsNode D (v ++ [T[i]'(by omega)]))
    (hopt : (longestNodeSuffix D (T.take (i_max + 1))).length ≤ i_max + 1 - (i - v.length)) :
    let i_p := i - (v.length - p.length)
    (longestNodeSuffix D (T.take (i_max + 1))).length ≤
      i_max + 1 - (i_p - (failure D p).length) := by
  intro i_p
  have hv_le : v.length ≤ i := by
    have := hv_suf.length_le; rw [List.length_take, min_eq_left (by omega)] at this; exact this
  have hp_le_v : p.length ≤ v.length := hp_pre.length_le
  have hf_lt : (failure D p).length < p.length := length_failure_lt D hp_ne
  have hstrict := kdense_strict_of_no_trans D T hi him hv_suf hno hopt
  by_contra hgt
  push Not at hgt
  set w := longestNodeSuffix D (T.take (i_max + 1))
  have hw_suf : w <:+ T.take (i_max + 1) := longestNodeSuffix_suffix D _
  have hw_node : IsNode D w := isNode_longestNodeSuffix D _
  have htake_len : (T.take (i_max + 1)).length = i_max + 1 := by
    rw [List.length_take, min_eq_left (by omega)]
  have hw_le_im : w.length ≤ i_max + 1 := by rw [← htake_len]; exact hw_suf.length_le
  set s := i_max + 1 - w.length
  have hs_gt : i - v.length < s := by omega
  have hs_lt : s < i_p - (failure D p).length := by omega
  have hs_lt_ip : s < i_p := by omega
  have hw_eq : w = (T.take (i_max + 1)).drop s := by
    rcases hw_suf with ⟨pre, hpre⟩
    have hplen : pre.length = s := by
      have := congrArg List.length hpre; rw [List.length_append, htake_len] at this; omega
    rw [← hpre, List.drop_left' hplen]
  let u := w.take (i_p - s)
  have hu_node : IsNode D u := hw_node.of_prefix (List.take_prefix _ _)
  have hu_len : u.length = i_p - s := by
    rw [List.length_take, min_eq_left (by omega)]
  have hp_eq : p = (T.take i_p).drop (i - v.length) := by
    have hvi : v = (T.take i).drop (i - v.length) := by
      rcases hv_suf with ⟨pre, hpre⟩
      have hplen : pre.length = i - v.length := by
        have := congrArg List.length hpre
        rw [List.length_append, List.length_take, min_eq_left (by omega)] at this; omega
      rw [← hpre, List.drop_left' hplen]
    rcases hp_pre with ⟨tail, htail⟩
    have hv_len : v.length = p.length + tail.length := by rw [← htail, List.length_append]
    apply List.ext_getElem
    · rw [List.length_drop, List.length_take, min_eq_left (by omega)]
      dsimp only [i_p]; omega
    · intro idx h1 h2
      have hgetv : v[idx]'(by omega) = T[i - v.length + idx]'(by omega) := by
        rw [List.getElem_of_eq hvi, List.getElem_drop, List.getElem_take]
      have hgetp : p[idx]'h1 = v[idx]'(by omega) := by
        have h1' : (p ++ tail)[idx]'(by rw [List.length_append]; omega) = p[idx]'h1 :=
          List.getElem_append_left h1
        rw [← h1']
        exact List.getElem_of_eq htail _
      rw [List.getElem_drop, List.getElem_take, hgetp, hgetv]
  have hu_suf_p : u <:+ p := by
    refine ⟨p.take (s - (i - v.length)), ?_⟩
    apply List.ext_getElem
    · rw [List.length_append, List.length_take, hu_len, min_eq_left (by omega)]; dsimp [i_p]; omega
    · intro idx h1 h2
      have hgetp : p[idx]'h2 = T[i - v.length + idx]'(by omega) := by
        simp only [hp_eq, List.getElem_drop, List.getElem_take]
      by_cases hlt : idx < s - (i - v.length)
      · rw [List.getElem_append_left (by rw [List.length_take, min_eq_left (by omega)]; exact hlt),
          List.getElem_take]
      · rw [List.getElem_append_right (by rw [List.length_take, min_eq_left (by omega)]; omega)]
        simp only [u, List.getElem_take, hw_eq, List.getElem_drop, hgetp]
        congr 1
        rw [List.length_take, min_eq_left (by omega)]; omega
  have hfail_max := ((eq_failure_iff (P := D) hp_ne).mp rfl).2.2.2 u hu_suf_p
    (by rw [hu_len]; dsimp [i_p]; omega) hu_node
  rw [hu_len] at hfail_max; omega

/-- Helper: extracting a suffix of length `len` from `T.take j` when `u <:+ T.take j`
and `len ≤ u.length` gives the exact text slice `T[j - len .. j)`. -/
theorem suffix_getElem_eq_text {σ : ℕ} {T u : List (Fin σ)} {j : ℕ}
    (hj : j ≤ T.length) (hsuf : u <:+ T.take j) {d : ℕ} (hd : d < u.length) :
    u[u.length - 1 - d]'(by omega) = T[j - 1 - d]'(by
      have := hsuf.length_le; rw [List.length_take, min_eq_left hj] at this; omega) := by
  rcases hsuf with ⟨pre, hpre⟩
  have hplen : pre.length + u.length = j := by
    have := congrArg List.length hpre
    rw [List.length_append, List.length_take, min_eq_left hj] at this; exact this
  have h1 : (T.take j)[j - 1 - d]'(by rw [List.length_take, min_eq_left hj]; omega) =
      (pre ++ u)[j - 1 - d]'(by rw [List.length_append]; omega) := by
    simp only [hpre]
  rw [List.getElem_take] at h1
  rw [List.getElem_append_right (by omega)] at h1
  rw [h1]; congr 1; omega

end Papers.arxiv_1811_01248
