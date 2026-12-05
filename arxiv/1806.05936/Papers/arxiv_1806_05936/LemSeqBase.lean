module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bienvenu, Barbara F. Csima, Matthew
   Harrison-Trainor, "Optimal bounds for single-source Kolmogorov extractors", arXiv:1806.05936v1,
   https://arxiv.org/abs/1806.05936. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_05936.BipartiteHeavy

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# Base Case `k = 2` of Lemma 3.12

This module proves the `k = 2` base case (`lem_seq_base`) of Lemma 3.12 (`lem:seq`) in
Bienvenu–Csima–Harrison-Trainor (`arXiv:1806.05936v1`, Section 3.3, lines 697–762): every sequence
of `2`-uniform multi-hypergraphs `(G_n)` on `2 ^ n` vertices with
`#G_n.edges ≥ 2 ^ ((2 - β) * n - C)` contains, for every `D`, some `n ≥ N` and vertex subset `U`
of size `≤ 2 ^ (β * n)` inducing at least `2 ^ (β * n + D)` hyperedges.

## Main declarations

- `Papers.arxiv_1806_05936.lem_seq_base`: the `k = 2` base case of Lemma 3.12 (`lem:seq`),
  reducing multi-hypergraphs to simple equal-sided bipartite graphs via multiplicity truncation
  (`U_max`) and `exists_bipartite_simple_subgraph`, then invoking `exists_bipartite_heavy_subset`.

## Source correspondence

- `dimension_extractors_6.tex` (`arXiv:1806.05936v1`, Section 3.3,
  lines 697–762, base case `k = 2` of Lemma 3.12).
- Adapted from `arXiv:1806.05936v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1806_05936

open Filter
open scoped BigOperators Finset Nat

section LemSeqBase

/-- Heavy-subset existence for sequences of `2`-uniform multi-hypergraphs: for `β ∈ (0, 1)` and
any sequence `(G_n)` of `2`-uniform multi-hypergraphs on `2 ^ n` vertices with
`#G_n.edges ≥ 2 ^ ((2 - β) * n - C)` (for all `n ≥ N`), for every `D : ℕ` there exist `n ≥ N` and
`U ⊆ (G_n).verts` with `#U ≤ 2 ^ (β * n)` and `edgeCount (G_n) U ≥ 2 ^ (β * n + D)`. -/
theorem lem_seq_base.{u} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {C : ℝ} {N : ℕ}
    {E : ℕ → Type u} (G : ∀ n : ℕ, MultiHypergraph (Fin (2 ^ n)) (E n))
    (hverts : ∀ n ≥ N, (G n).verts = Finset.univ)
    (hunif : ∀ n ≥ N, (G n).IsUniform 2)
    (hedges : ∀ n ≥ N, (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C) ≤ (#(G n).edges : ℝ)) (D : ℕ) :
    ∃ n ≥ N, ∃ U ⊆ (G n).verts,
      (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) ∧
      (2 : ℝ) ^ (β * (n : ℝ) + (D : ℝ)) ≤ (edgeCount (G n) U : ℝ) := by
  classical
  let C' : ℝ := C + (D : ℝ) + 6
  obtain ⟨N_bip, hN_bip⟩ := exists_bipartite_heavy_subset hβ0 hβ1 (C := C') (D := D)
  have hev : ∀ᶠ n : ℕ in atTop,
      (4 : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ) - 1) ∧
      (2 : ℝ) ^ (β * (n : ℝ) + (D : ℝ) + 1) ≤ (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C) ∧
      (2 : ℝ) ^ (β * (n : ℝ) - 1) ≤ (Nat.choose (2 ^ n) 2 : ℝ) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ) - 1) := by
      have ht : Tendsto (fun m : ℕ ↦ β * (m : ℝ) - 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop hβ0).atTop_add tendsto_const_nhds
      exact (ht.eventually (eventually_ge_atTop (2 : ℝ))).mono fun m hm ↦ by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (β * (m : ℝ) - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
    have h2 : ∀ᶠ n : ℕ in atTop,
        (2 : ℝ) ^ (β * (n : ℝ) + (D : ℝ) + 1) ≤ (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C) := by
      have ht : Tendsto (fun m : ℕ ↦ (2 - 2 * β) * (m : ℝ) - (C + (D : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)).atTop_add tendsto_const_nhds
      exact (ht.eventually (eventually_ge_atTop 0)).mono fun m hm ↦
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : ∀ᶠ n : ℕ in atTop,
        (2 : ℝ) ^ (β * (n : ℝ) - 1) ≤ (Nat.choose (2 ^ n) 2 : ℝ) := by
      refine (eventually_ge_atTop 3).mono fun m hm ↦ ?_
      have h2m : 4 ≤ 2 ^ m := by
        calc 4 ≤ 2 ^ 3 := by decide
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      have hch : 2 ^ m ≤ Nat.choose (2 ^ m) 2 := by
        rw [Nat.choose_two_right]
        have hsub : 2 ≤ 2 ^ m - 1 := by omega
        have hmul : 2 ^ m * 2 ≤ 2 ^ m * (2 ^ m - 1) := Nat.mul_le_mul_left (2 ^ m) hsub
        omega
      have hle1 : (2 : ℝ) ^ (β * (m : ℝ) - 1) ≤ (2 : ℝ) ^ (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      rw [Real.rpow_natCast] at hle1
      exact hle1.trans (by exact_mod_cast hch)
    exact h1.and (h2.and h3)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  let n : ℕ := max (max N N_bip) (max N₁ 3)
  have hnN : N ≤ n := (le_max_left N N_bip).trans (le_max_left _ _)
  have hnBip : N_bip ≤ n := (le_max_right N N_bip).trans (le_max_left _ _)
  have hn1 : N₁ ≤ n := (le_max_left N₁ 3).trans (le_max_right _ _)
  have hn3 : 3 ≤ n := (le_max_right N₁ 3).trans (le_max_right _ _)
  obtain ⟨h4_le, hsub_le, hch_ge⟩ := hN₁ n hn1
  let pairs : Finset (Finset (Fin (2 ^ n))) := (Finset.univ : Finset (Fin (2 ^ n))).powersetCard 2
  have hpairs_card : #pairs = Nat.choose (2 ^ n) 2 := by
    simp [pairs]
  let mult (e : Finset (Fin (2 ^ n))) : ℕ := #((G n).edges.filter fun id ↦ (G n).inc id = e)
  have hsum_mult : ∑ e ∈ pairs, mult e = #(G n).edges := by
    calc
      ∑ e ∈ pairs, mult e
        = ∑ e ∈ pairs, ∑ id ∈ (G n).edges, if (G n).inc id = e then 1 else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ Finset.card_filter _ _
      _ = ∑ id ∈ (G n).edges, ∑ e ∈ pairs, if (G n).inc id = e then 1 else 0 := Finset.sum_comm
      _ = ∑ _id ∈ (G n).edges, 1 := by
          refine Finset.sum_congr rfl fun id hid ↦ ?_
          have hmem : (G n).inc id ∈ pairs :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hunif n hnN id hid⟩
          simp [hmem]
      _ = #(G n).edges := by simp
  let p_cnt : ℕ := Nat.floor ((2 : ℝ) ^ (β * (n : ℝ) - 1))
  have hp_ge4 : 4 ≤ p_cnt := Nat.le_floor h4_le
  have hp_le_pow : (p_cnt : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ) - 1) := Nat.floor_le (by positivity)
  have hp_ge_half : (2 : ℝ) ^ (β * (n : ℝ) - 2) ≤ (p_cnt : ℝ) := by
    have hlt : (2 : ℝ) ^ (β * (n : ℝ) - 1) < (p_cnt : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (2 : ℝ) ^ (β * (n : ℝ) - 1) = 2 * (2 : ℝ) ^ (β * (n : ℝ) - 2) := by
      rw [show β * (n : ℝ) - 1 = (β * (n : ℝ) - 2) + 1 by ring, Real.rpow_add (by norm_num),
        Real.rpow_one]
      ring
    linarith
  have hp_le_pairs : p_cnt ≤ #pairs := by
    rw [hpairs_card]
    exact_mod_cast hp_le_pow.trans hch_ge
  obtain ⟨P, hP_sub, hP_card, hP_ord, _⟩ := exists_subset_largest_sum pairs mult p_cnt hp_le_pairs
  let Umax : Finset (Fin (2 ^ n)) := P.biUnion id
  have hUmax_card : (#Umax : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := by
    have h1 : #Umax ≤ ∑ e ∈ P, #e := Finset.card_biUnion_le
    have h2 : ∑ e ∈ P, #e = 2 * p_cnt := by
      calc
        ∑ e ∈ P, #e = ∑ _e ∈ P, 2 :=
          Finset.sum_congr rfl fun e he ↦ (Finset.mem_powersetCard.mp (hP_sub he)).2
        _ = 2 * p_cnt := by rw [Finset.sum_const, smul_eq_mul, hP_card]; ring
    have h3 : (#Umax : ℝ) ≤ 2 * (p_cnt : ℝ) := by exact_mod_cast (h1.trans_eq h2)
    have h4 : 2 * (2 : ℝ) ^ (β * (n : ℝ) - 1) = (2 : ℝ) ^ (β * (n : ℝ)) := by
      rw [show β * (n : ℝ) = (β * (n : ℝ) - 1) + 1 by ring, Real.rpow_add (by norm_num),
        Real.rpow_one]
      ring
    linarith [mul_le_mul_of_nonneg_left hp_le_pow (by norm_num : (0 : ℝ) ≤ 2)]
  by_cases hUmax_big : (2 : ℝ) ^ (β * (n : ℝ) + (D : ℝ)) ≤ (edgeCount (G n) Umax : ℝ)
  · exact ⟨n, hnN, Umax, hverts n hnN ▸ Finset.subset_univ Umax, hUmax_card, hUmax_big⟩
  · push Not at hUmax_big
    have hsumP_le : ∑ e ∈ P, mult e ≤ edgeCount (G n) Umax := by
      have hdisj_sum : ∑ e ∈ P, mult e =
          #((G n).edges.filter fun id ↦ (G n).inc id ∈ P) := by
        calc
          ∑ e ∈ P, mult e
            = ∑ e ∈ P, ∑ id ∈ (G n).edges, if (G n).inc id = e then 1 else 0 := by
              refine Finset.sum_congr rfl fun e _ ↦ Finset.card_filter _ _
          _ = ∑ id ∈ (G n).edges, ∑ e ∈ P, if (G n).inc id = e then 1 else 0 := Finset.sum_comm
          _ = ∑ id ∈ (G n).edges, if (G n).inc id ∈ P then 1 else 0 := by
              refine Finset.sum_congr rfl fun id _ ↦ ?_
              by_cases hmem : (G n).inc id ∈ P <;> simp [hmem]
          _ = #((G n).edges.filter fun id ↦ (G n).inc id ∈ P) := (Finset.card_filter _ _).symm
      rw [hdisj_sum, edgeCount_def]
      refine Finset.card_le_card fun id hid ↦ ?_
      obtain ⟨hidE, hidP⟩ := Finset.mem_filter.mp hid
      refine mem_inducedEdges_iff.mpr ⟨hidE, fun v hv ↦ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨(G n).inc id, hidP, hv⟩
    have hsumP_lt : (∑ e ∈ P, (mult e : ℝ)) < (2 : ℝ) ^ (β * (n : ℝ) + (D : ℝ)) :=
      (by exact_mod_cast hsumP_le : (∑ e ∈ P, (mult e : ℝ)) ≤ (edgeCount (G n) Umax : ℝ)).trans_lt
        hUmax_big
    have hmult_lt : ∀ e ∈ pairs \ P, (mult e : ℝ) < (2 : ℝ) ^ ((D : ℝ) + 2) := by
      have hex_min : ∃ e₀ ∈ P, (mult e₀ : ℝ) < (2 : ℝ) ^ ((D : ℝ) + 2) := by
        by_contra hall
        push Not at hall
        have hge : (#P : ℝ) * (2 : ℝ) ^ ((D : ℝ) + 2) ≤ (∑ e ∈ P, (mult e : ℝ)) := by
          calc
            (#P : ℝ) * (2 : ℝ) ^ ((D : ℝ) + 2) = ∑ _e ∈ P, (2 : ℝ) ^ ((D : ℝ) + 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ e ∈ P, (mult e : ℝ) := Finset.sum_le_sum hall
        rw [hP_card] at hge
        have hmul : (2 : ℝ) ^ (β * (n : ℝ) + (D : ℝ)) ≤
            (p_cnt : ℝ) * (2 : ℝ) ^ ((D : ℝ) + 2) := by
          have e1 : (2 : ℝ) ^ (β * (n : ℝ) + (D : ℝ)) =
              (2 : ℝ) ^ (β * (n : ℝ) - 2) * (2 : ℝ) ^ ((D : ℝ) + 2) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          rw [e1]
          exact mul_le_mul_of_nonneg_right hp_ge_half (by positivity)
        linarith
      obtain ⟨e₀, he₀P, he₀_lt⟩ := hex_min
      intro e he
      have hle : mult e ≤ mult e₀ := hP_ord e₀ he₀P e he
      exact (by exact_mod_cast hle : (mult e : ℝ) ≤ (mult e₀ : ℝ)).trans_lt he₀_lt
    let S₀ : Finset (Finset (Fin (2 ^ n))) := (pairs \ P).filter fun e ↦ 0 < mult e
    have hS₀_card : (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C - (D : ℝ) - 3) ≤ (#S₀ : ℝ) := by
      have hrem_sum : (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C - 1) ≤ (∑ e ∈ pairs \ P, (mult e : ℝ)) := by
        have hsplit : ∑ e ∈ pairs, mult e = (∑ e ∈ P, mult e) + (∑ e ∈ pairs \ P, mult e) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hP_sub]
        have hsplitR : (#(G n).edges : ℝ) =
            (∑ e ∈ P, (mult e : ℝ)) + (∑ e ∈ pairs \ P, (mult e : ℝ)) := by
          rw [← hsum_mult, hsplit]
          push_cast
          rfl
        have hedges_n := hedges n hnN
        have hhalf1 : (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C) =
            2 * (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C - 1) := by
          rw [show (2 - β) * (n : ℝ) - C = ((2 - β) * (n : ℝ) - C - 1) + 1 by ring,
            Real.rpow_add (by norm_num), Real.rpow_one]
          ring
        have hhalf2 : (2 : ℝ) ^ (β * (n : ℝ) + (D : ℝ) + 1) =
            2 * (2 : ℝ) ^ (β * (n : ℝ) + (D : ℝ)) := by
          rw [show β * (n : ℝ) + (D : ℝ) + 1 = (β * (n : ℝ) + (D : ℝ)) + 1 by ring,
            Real.rpow_add (by norm_num), Real.rpow_one]
          ring
        linarith
      have hsum_le_S₀ : (∑ e ∈ pairs \ P, (mult e : ℝ)) ≤ (#S₀ : ℝ) * (2 : ℝ) ^ ((D : ℝ) + 2) := by
        have hfilt : ∑ e ∈ pairs \ P, (mult e : ℝ) = ∑ e ∈ S₀, (mult e : ℝ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot ↦ ?_
          have h0 : mult e = 0 := by
            have : ¬(0 < mult e) := fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨he, hpos⟩)
            omega
          simp [h0]
        rw [hfilt]
        calc
          ∑ e ∈ S₀, (mult e : ℝ) ≤ ∑ _e ∈ S₀, (2 : ℝ) ^ ((D : ℝ) + 2) :=
            Finset.sum_le_sum fun e he ↦ (hmult_lt e (Finset.mem_filter.mp he).1).le
          _ = (#S₀ : ℝ) * (2 : ℝ) ^ ((D : ℝ) + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hprod : (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C - (D : ℝ) - 3) * (2 : ℝ) ^ ((D : ℝ) + 2) =
          (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C - 1) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      exact le_of_mul_le_mul_right (by linarith [hrem_sum.trans hsum_le_S₀])
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((D : ℝ) + 2))
    have hS₀_unif : ∀ e ∈ S₀, #e = 2 := fun e he ↦
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).2
    obtain ⟨L, R, hdisj, hLcard, hRcard, hcut⟩ := exists_bipartite_simple_subgraph hn3 S₀ hS₀_unif
    let S : Finset (Finset (Fin (2 ^ n))) :=
      S₀.filter fun e ↦ (e ∩ L).Nonempty ∧ (e ∩ R).Nonempty
    have hS_bip : ∀ e ∈ S, #e = 2 ∧ (e ∩ L).Nonempty ∧ (e ∩ R).Nonempty := by
      intro e he
      obtain ⟨heS₀, hLR⟩ := Finset.mem_filter.mp he
      exact ⟨hS₀_unif e heS₀, hLR⟩
    have hS_card : (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C') ≤ (#S : ℝ) := by
      have h8 : (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
      have hprod : (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C') =
          (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C - (D : ℝ) - 3) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [C']; ring
      have h1 : (5 : ℝ) * (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C') ≤ (#S₀ : ℝ) := by
        calc
          (5 : ℝ) * (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C')
            ≤ (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C') :=
              mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = (2 : ℝ) ^ ((2 - β) * (n : ℝ) - C - (D : ℝ) - 3) := hprod
          _ ≤ (#S₀ : ℝ) := hS₀_card
      linarith
    obtain ⟨U, hU_card, hU_S⟩ := hN_bip n hnBip L R S hdisj hLcard hRcard hS_bip hS_card
    have hS_le_G : #(S.filter fun e ↦ e ⊆ U) ≤ edgeCount (G n) U := by
      rw [edgeCount_def]
      refine Finset.card_le_card_of_surjOn (G n).inc fun e he ↦ ?_
      have he' : e ∈ S.filter (fun e ↦ e ⊆ U) := he
      have heS₀ : e ∈ S₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).1
      have hpos : 0 < mult e := (Finset.mem_filter.mp heS₀).2
      obtain ⟨id, hid⟩ := Finset.card_pos.mp hpos
      obtain ⟨hidE, hidInc⟩ := Finset.mem_filter.mp hid
      refine ⟨id, ?_, hidInc⟩
      rw [Finset.mem_coe, mem_inducedEdges_iff, hidInc]
      exact ⟨hidE, (Finset.mem_filter.mp he').2⟩
    exact ⟨n, hnN, U, hverts n hnN ▸ Finset.subset_univ U, hU_card,
      hU_S.trans (by exact_mod_cast hS_le_G)⟩

end LemSeqBase

end Papers.arxiv_1806_05936

end
