module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Liu, Jan Vondrak, "Submodular
   Optimization in the MapReduce Model", arXiv:1810.01489, https://arxiv.org/abs/1810.01489.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_1810_01489.DenseUnknownOpt
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing Knowledge of `OPT`: Sparse & Combined 2-Round Algorithms (Appendix A.2)

This module formalizes Algorithm 7 (sparse inputs) and the combined 2-round
`(1/2 - ε)`-approximation theorem from Appendix A of Liu and Vondrak, *Submodular Optimization
in the MapReduce Model* (`arXiv:1810.01489`):

1. **Algorithm 7 (`alg:one-half-two-round-sparse-class`, `main.tex:394-415`)**: each machine
   sends its `4k` largest elements to `C` (`≤ 4 m k` total elements), and `C` runs
   `ThresholdGreedy` over the received elements for `L = ⌈log₂ k / ε⌉` geometric thresholds.
2. **Sparse Lemma (`main.tex:419-430`)**: deterministic memory bound `≤ 4 m k`, balls-and-bins
   bound (`1 - m exp (-9k/5)` that all large elements reach `C`), and approximation guarantee
   (`1 - k exp (-9k/5)` that Algorithm 7 achieves `(1/2 - ε) OPT`).
3. **Combined Theorem (`main.tex:432-434`)**: running Algorithms 6 and 7 in parallel and
   returning the better solution yields a 2-round `(1/2 - ε)`-approximation for every input
   (dense or sparse) with probability at least `1 - exp (-4k/5)`.

## Main definitions

* `Papers.arxiv_1810_01489.sparseCentralInput`, `Papers.arxiv_1810_01489.sparseTwoRoundAlg`:
  Algorithm 7 (`alg:one-half-two-round-sparse-class`, `main.tex:394-415`).
* `Papers.arxiv_1810_01489.combinedTwoRoundAlg`: parallel combination of Algorithms 6 and 7.

## Main results

* `Papers.arxiv_1810_01489.sparseTwoRoundSentCard_le`: deterministic memory bound `≤ 4mk`.
* `Papers.arxiv_1810_01489.sparseTwoRoundAlg_approx_prob`,
  `Papers.arxiv_1810_01489.sparseTwoRound_allLarge_prob`: Lemma at `main.tex:419-430`.
* `Papers.arxiv_1810_01489.combinedTwoRoundAlg_approx_prob`: Theorem at `main.tex:432-434`.

## References

* Paul Liu and Jan Vondrak, *Submodular Optimization in the MapReduce Model*, SOSA 2019 /
  `arXiv:1810.01489`, Appendix A.
-/

public section

namespace Papers.arxiv_1810_01489

open Cslib.Algorithms.Lean.Submodular Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ## Algorithm 7: 2-round `(1/2 - ε)`-approximation for sparse inputs -/

/-- Elements sent to central machine `C` in Round 1 of Algorithm 7: each machine sends its
`4k` largest elements (taking the prefix of `machineSublist`, which preserves the decreasing
`f({e})` order of `order`). -/
def sparseCentralInput {α : Type*} {m : ℕ} (k : ℕ) (order : List α)
    (assign : Fin order.length → Fin m) : List α :=
  (List.finRange m).flatMap fun i => (machineSublist order assign i).take (4 * k)

/-- **Algorithm 7** (`main.tex:394-415`, Algorithm `alg:one-half-two-round-sparse-class`):
Each machine sends its `4k` largest elements to `C`; `C` runs `ThresholdGreedy` over the
received elements `S` for `τ_j = v (1 + ε)^j / k` (`j = 1, …, ⌈log₂ k / ε⌉`) and returns the
best solution. -/
noncomputable def sparseTwoRoundAlg {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (order : List α)
    (assign : Fin order.length → Fin m) : Finset α :=
  let S := sparseCentralInput k order assign
  let v := maxSingletonVal f S
  let L := numGuesses k ε
  bestOfList f ((List.range L).map fun idx =>
    thresholdGreedy f k S ∅ (guessThreshold v k ε (idx + 1)))

/-- **Sparse memory bound** (`main.tex:430`):
Total elements sent to the central machine `C` in Algorithm 7 is deterministically at most
`4 m k` (hence `O(√(nk))` when `m = O(√(n / k))`). -/
theorem sparseTwoRoundSentCard_le {α : Type*} {m : ℕ} (k : ℕ) (order : List α)
    (assign : Fin order.length → Fin m) :
    (sparseCentralInput k order assign).length ≤ 4 * m * k := by
  unfold sparseCentralInput
  rw [List.length_flatMap]
  calc ((List.finRange m).map fun i => ((machineSublist order assign i).take (4 * k)).length).sum
      ≤ ((List.finRange m).map fun _ => 4 * k).sum := by
        have hle : ∀ (L : List (Fin m)) (g₁ g₂ : Fin m → ℕ),
            (∀ x, g₁ x ≤ g₂ x) → (L.map g₁).sum ≤ (L.map g₂).sum := by
          intro L g₁ g₂ h
          induction L with
          | nil => simp
          | cons a rest ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (h a) ih
        exact hle _ _ _ fun i => List.length_take_le _ _
    _ = 4 * m * k := by
        rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
        ring

/-- Deterministic guarantee for Algorithm 7: whenever every large optimal element
`o ∈ O ∩ largeElems` is received by `C` (i.e. lies in `S`), Algorithm 7 returns a `(1/2 - ε)`
approximation. -/
theorem sparseTwoRoundAlg_approx_of_optLarge_subset {α : Type*} [DecidableEq α] {m : ℕ}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : f ∅ = 0)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {order : List α} {assign : Fin order.length → Fin m}
    {O : Finset α} (hOk : O.card ≤ k)
    (hOf : f O = optVal f order.toFinset k)
    (hO_large : ∀ o ∈ O, optVal f order.toFinset k / (2 * (k : ℝ)) ≤ f {o} →
      o ∈ sparseCentralInput k order assign) :
    (sparseTwoRoundAlg f k ε order assign).card ≤ k ∧
      (1 / 2 - ε) * optVal f order.toFinset k ≤ f (sparseTwoRoundAlg f k ε order assign) := by
  set V := order.toFinset
  set OPT := optVal f V k
  set S := sparseCentralInput k order assign
  set v := maxSingletonVal f S
  have hOPT_nn : 0 ≤ OPT := optVal_nonneg hf0.ge V k
  have hv_lo : OPT / (2 * (k : ℝ)) ≤ v := by
    rcases hOPT_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_div]
      exact maxSingletonVal_nonneg f S
    · have hsum_ge : OPT ≤ ∑ o ∈ O, f {o} := by
        have h := hf.sub_le_sum_marginalGain_of_monotone hmono ∅ O
        rw [hOf, hf0, sub_zero, Finset.sdiff_empty] at h
        simpa only [marginalGain_empty_of_map_empty hf0] using h
      have hO_ne : O.Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty] at hE
        rw [hE, Finset.sum_empty] at hsum_ge
        linarith
      obtain ⟨o, hoO, ho_max⟩ := Finset.exists_max_image O (fun x => f {x}) hO_ne
      have hfo_ge : OPT / (2 * (k : ℝ)) ≤ f {o} := by
        have hle_sum : ∑ x ∈ O, f {x} ≤ (O.card : ℝ) * f {o} := by
          calc ∑ x ∈ O, f {x} ≤ ∑ _x ∈ O, f {o} := Finset.sum_le_sum fun x hx => ho_max x hx
            _ = (O.card : ℝ) * f {o} := by simp
        have hO_le_k : (O.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hOk
        have hfo_nn : 0 ≤ f {o} := hf0.ge.trans (hmono (Finset.empty_subset _))
        have hmul : OPT ≤ (k : ℝ) * f {o} :=
          hsum_ge.trans (hle_sum.trans (mul_le_mul_of_nonneg_right hO_le_k hfo_nn))
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have h1 : OPT / (k : ℝ) ≤ f {o} := (div_le_iff₀' hk_pos).mpr hmul
        have h2 : OPT / (2 * (k : ℝ)) ≤ OPT / (k : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith
        exact h2.trans h1
      exact hfo_ge.trans (le_maxSingletonVal f (hO_large o hoO hfo_ge))
  refine approx_of_guess_family hmono hf0 hk hε0 hε1 hv_lo
    (fun j => thresholdGreedy f k S ∅ (guessThreshold v k ε j)) ?_ ?_ ?_
  · intro j _ _
    exact card_thresholdGreedy_le f S (by simp) _
  · intro j _ _ hle
    set τ := guessThreshold v k ε j
    set G := thresholdGreedy f k S ∅ τ
    have hcard_le : G.card ≤ k := card_thresholdGreedy_le f S (by simp) τ
    rcases hcard_le.eq_or_lt with hfull | hlt
    · refine min_le_of_left_le ?_
      have hgain := gain_thresholdGreedy f k S ∅ τ
      rw [hf0, Finset.card_empty, Nat.sub_zero, zero_add, hfull] at hgain
      exact hgain
    · refine min_le_of_right_le ?_
      have hsubm : f O - f G ≤ ∑ o ∈ O \ G, marginalGain f G o :=
        hf.sub_le_sum_marginalGain_of_monotone hmono G O
      have hterm : ∀ o ∈ O \ G, marginalGain f G o ≤ OPT / (2 * (k : ℝ)) := by
        intro o ho
        obtain ⟨hoO, hoG⟩ := Finset.mem_sdiff.mp ho
        by_cases hbig : OPT / (2 * (k : ℝ)) ≤ f {o}
        · exact (marginalGain_lt_of_notMem_thresholdGreedy hf S ∅ τ hlt
            (hO_large o hoO hbig) hoG).le.trans hle
        · push Not at hbig
          have hsub_mg : marginalGain f G o ≤ marginalGain f ∅ o :=
            hf.marginalGain_le o (Finset.empty_subset G) hoG
          rw [marginalGain_empty_of_map_empty hf0] at hsub_mg
          exact hsub_mg.trans hbig.le
      have hsum_le : ∑ o ∈ O \ G, marginalGain f G o ≤ OPT / 2 := by
        calc ∑ o ∈ O \ G, marginalGain f G o
            ≤ ∑ _o ∈ O \ G, OPT / (2 * (k : ℝ)) := Finset.sum_le_sum hterm
          _ = ((O \ G).card : ℝ) * (OPT / (2 * (k : ℝ))) := by simp
          _ ≤ (k : ℝ) * (OPT / (2 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hOk)
                (div_nonneg hOPT_nn (by positivity))
          _ = OPT / 2 := by
              have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hk_ne]
      linarith
  · intro j _ _ hOPT_pos hτ_le_v
    have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_lo
    obtain ⟨e, heS, hfe⟩ := exists_eq_maxSingletonVal f hv_pos
    set G := thresholdGreedy f k S ∅ (guessThreshold v k ε j)
    have hG_ne : G ≠ ∅ := by
      intro hEmpty
      have hcard_lt : G.card < k := by rw [hEmpty, Finset.card_empty]; omega
      have hnot : e ∉ G := by rw [hEmpty]; exact Finset.notMem_empty e
      have hlt : marginalGain f G e < guessThreshold v k ε j :=
        marginalGain_lt_of_notMem_thresholdGreedy hf S ∅ (guessThreshold v k ε j)
          hcard_lt heS hnot
      rw [hEmpty, marginalGain_empty_of_map_empty hf0, hfe] at hlt
      linarith
    have hG_card : 1 ≤ G.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hG_ne)
    have hgain := gain_thresholdGreedy f k S ∅ (guessThreshold v k ε j)
    rw [hf0, Finset.card_empty, Nat.sub_zero, zero_add] at hgain
    have hτ_nn : 0 ≤ guessThreshold v k ε j := guessThreshold_nonneg hv_pos.le k hε0.le j
    have hge1 : (1 : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hG_card
    nlinarith

/-- Per-bin Chernoff bound for uniform random partitioning of a sparse set of at most `√(nk)`
elements into `m ≥ √(n/k)` machines: for any fixed machine `i₀` and subset `B` of indices with
`|B| ≤ √(nk)`, the probability that `≥ 4k` elements of `B` land on `i₀` is at most
`exp (-9k / 5)`. -/
private theorem partition_bin_load_tail {n m k : ℕ} [NeZero m]
    (B : Finset (Fin n)) (hB : (B.card : ℝ) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)))
    (hm : Real.sqrt ((n : ℝ) / (k : ℝ)) ≤ (m : ℝ)) (i₀ : Fin m) :
    ((partitionPMF n m).toOuterMeasure
      {assign | 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}).toReal ≤
      Real.exp (-(9 * (k : ℝ) / 5)) := by
  let score : Fin n → Fin m → ℝ := fun j i => if j ∈ B ∧ i = i₀ then 1 else 0
  have hscore : ∀ j a, a ∈ (uniformOfFintype (Fin m)).support →
      score j a ∈ Set.Icc (0 : ℝ) 1 := by
    intro j a _; dsimp only [score]; split_ifs <;> simp
  have hmean_le : ∑ j : Fin n, ∑ a : Fin m,
      (uniformOfFintype (Fin m) a).toReal * score j a ≤ (k : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have hterm : ∀ j : Fin n, ∑ a : Fin m,
        (uniformOfFintype (Fin m) a).toReal * score j a =
        if j ∈ B then (1 : ℝ) / (m : ℝ) else 0 := by
      intro j
      by_cases hj : j ∈ B
      · rw [ite_eq_left hj, Finset.sum_eq_single i₀]
        · simp [score, hj, uniformOfFintype_apply, ENNReal.toReal_inv]
        · intro a _ hne; simp [score, hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [score, hj]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one_div]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hB0 : B.card = 0 := by
        simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero] at hB
        exact_mod_cast le_antisymm hB (Nat.cast_nonneg _)
      simp [hB0]
    · rw [div_le_iff₀ hm_pos]
      calc (B.card : ℝ) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) := hB
        _ = (k : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ)) := by
            have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
            rw [Real.sqrt_div (Nat.cast_nonneg n), Real.sqrt_mul (Nat.cast_nonneg n)]
            have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
            have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk0.le
            field_simp [hsk]; rw [hsq]
        _ ≤ (k : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg k)
  have hchernoff := pi_sum_ge_one_add_mul
    (fun _ : Fin n => uniformOfFintype (Fin m)) score hscore hmean_le (δ := 3) (by norm_num)
  have hsub : {assign : Fin n → Fin m | 4 * k ≤ (B.filter (fun j => assign j = i₀)).card} ⊆
      {assign : Fin n → Fin m | (1 + (3 : ℝ)) * (k : ℝ) ≤ ∑ j : Fin n, score j (assign j)} := by
    intro assign hassign
    simp only [Set.mem_ofPred_eq] at hassign ⊢
    have hsum_eq : ∑ j : Fin n, score j (assign j) =
        ((B.filter (fun j => assign j = i₀)).card : ℝ) := by
      simp only [score]
      rw [Finset.sum_boole]
      congr 2; ext j; simp
    rw [hsum_eq]
    have hcast : ((4 * k : ℕ) : ℝ) ≤ ((B.filter (fun j => assign j = i₀)).card : ℝ) := by
      exact_mod_cast hassign
    push_cast at hcast
    linarith
  have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((partitionPMF n m).toOuterMeasure.mono hsub)
  rw [partitionPMF_eq] at hmono ⊢
  refine hmono.trans (hchernoff.trans_eq (congrArg Real.exp ?_))
  ring

/-- For a sparse input in decreasing `f({e})` order, any single large element `order[idx]` is
missed by `sparseCentralInput` with probability at most `exp (-9k / 5)`. -/
private theorem sparse_single_elem_miss_le {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    {f : Finset α → ℝ} {k : ℕ} {order : List α} (horder : order.Nodup)
    (hsorted : order.Pairwise (fun a b => f {b} ≤ f {a}))
    (hsparse : IsSparseInput f order.toFinset k)
    (hm : Real.sqrt ((order.length : ℝ) / (k : ℝ)) ≤ (m : ℝ))
    (idx : Fin order.length) (hidx_large : order[idx] ∈ largeElems f order.toFinset k) :
    ((partitionPMF order.length m).toOuterMeasure
      {assign | order[idx] ∉ sparseCentralInput k order assign}).toReal ≤
      Real.exp (-(9 * (k : ℝ) / 5)) := by
  let n := order.length
  set V := order.toFinset
  let B : Finset (Fin order.length) := Finset.univ.filter fun j : Fin order.length => j.1 < idx.1
  have hB_card : (B.card : ℝ) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) := by
    have hB_sub_large : B.card ≤ (largeElems f V k).card := by
      have hinj : Function.Injective (fun j : Fin order.length => order[j]) := fun a b hab =>
        Fin.ext ((List.Nodup.getElem_inj_iff horder).mp hab)
      rw [← Finset.card_image_of_injective B hinj]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hx
      have hj_lt : j.1 < idx.1 := (Finset.mem_filter.mp hjB).2
      rw [List.pairwise_iff_getElem] at hsorted
      have hge : f {order[idx]} ≤ f {order[j]} := hsorted j.1 idx.1 j.2 idx.2 hj_lt
      have hlarge_idx : optVal f V k / (2 * (k : ℝ)) ≤ f {order[idx]} :=
        (mem_largeElems.mp hidx_large).2
      exact mem_largeElems.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem j.2), hlarge_idx.trans hge⟩
    have hV_card : V.card = n := List.toFinset_card_of_nodup horder
    exact (by exact_mod_cast hB_sub_large : (B.card : ℝ) ≤ ((largeElems f V k).card : ℝ)).trans
      (by rw [← hV_card]; exact hsparse.card_le)
  have hmiss_imp : ∀ assign : Fin order.length → Fin m,
      order[idx] ∉ sparseCentralInput k order assign →
      4 * k ≤ (B.filter (fun j => assign j = assign idx)).card := by
    intro assign hnot
    by_contra hlt; push Not at hlt
    apply hnot
    unfold sparseCentralInput
    rw [List.mem_flatMap]
    refine ⟨assign idx, List.mem_finRange _, ?_⟩
    let L := (List.finRange order.length).filter (fun j => decide (assign j = assign idx))
    have hidx_L : idx ∈ L := List.mem_filter.mpr ⟨List.mem_finRange _, by simp⟩
    obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.mem_iff_getElem.mp hidx_L
    have hpos_lt_4k : pos < 4 * k := by
      have hpw : L.Pairwise (· < ·) :=
        (List.pairwise_lt_finRange order.length).sublist List.filter_sublist
      have htake_nodup : (L.take pos).Nodup :=
        ((List.nodup_finRange order.length).sublist List.filter_sublist).sublist
          (List.take_sublist _ _)
      have hlen_eq : pos = (L.take pos).toFinset.card := by
        rw [List.toFinset_card_of_nodup htake_nodup, List.length_take, Nat.min_eq_left hpos_lt.le]
      rw [hlen_eq]
      refine lt_of_le_of_lt (Finset.card_le_card ?_) hlt
      intro j hj
      have hj_take : j ∈ L.take pos := List.mem_toFinset.mp hj
      obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hj_take
      have hq_pos : q < pos := by
        rw [List.length_take, Nat.min_eq_left hpos_lt.le] at hq_lt; exact hq_lt
      have hq_L : L[q]'(hq_pos.trans hpos_lt) = j := by simpa [List.getElem_take] using hq_eq
      rw [List.pairwise_iff_getElem] at hpw
      have hj_lt_idx : j < idx := hq_L ▸ hpos_eq ▸ hpw q pos (hq_pos.trans hpos_lt) hpos_lt hq_pos
      have hj_asgn : assign j = assign idx := by
        simpa [L] using (List.mem_filter.mp (List.mem_of_mem_take hj_take)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt_idx⟩, hj_asgn⟩
    rw [machineSublist_eq, ← List.map_take]
    refine List.mem_map.mpr ⟨idx, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨pos, by rw [List.length_take]; exact lt_min hpos_lt_4k hpos_lt,
      by rw [List.getElem_take]; exact hpos_eq⟩
  have hsub : {assign : Fin order.length → Fin m | order[idx] ∉ sparseCentralInput k order assign} ⊆
      ⋃ i₀ ∈ (Finset.univ : Finset (Fin m)),
        {assign | assign idx = i₀ ∧ 4 * k ≤ (B.filter (fun j => assign j = i₀)).card} := by
    intro assign hnot
    exact Set.mem_biUnion (Finset.mem_univ (assign idx)) ⟨rfl, hmiss_imp assign hnot⟩
  have hmono_m := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((partitionPMF order.length m).toOuterMeasure.mono hsub)
  refine hmono_m.trans ?_
  have hunion : ((partitionPMF n m).toOuterMeasure
      (⋃ i₀ ∈ (Finset.univ : Finset (Fin m)),
        {assign | assign idx = i₀ ∧ 4 * k ≤ (B.filter (fun j => assign j = i₀)).card})).toReal ≤
      ∑ i₀ : Fin m, ((partitionPMF n m).toOuterMeasure
        {assign | assign idx = i₀ ∧ 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}).toReal := by
    have h1 := MeasureTheory.measure_biUnion_finset_le (μ := (partitionPMF n m).toOuterMeasure)
      (Finset.univ : Finset (Fin m))
      (fun i₀ => {assign | assign idx = i₀ ∧ 4 * k ≤ (B.filter (fun j => assign j = i₀)).card})
    have h2 := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun _ _ => toOuterMeasure_ne_top _ _) h1
    rwa [ENNReal.toReal_sum (fun _ _ => toOuterMeasure_ne_top _ _)] at h2
  refine hunion.trans ?_
  have hper_i0 : ∀ i₀ : Fin m,
      ((partitionPMF n m).toOuterMeasure
        {assign | assign idx = i₀ ∧ 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}).toReal =
      (1 / (m : ℝ)) * ((partitionPMF n m).toOuterMeasure
        {assign | 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}).toReal := by
    intro i₀
    have hidx_not_B : idx ∉ B := by simp [B]
    have hshift : ∀ v : Fin m,
        ((partitionPMF n m).toOuterMeasure
          {assign | assign idx = v ∧ 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}).toReal =
        ((partitionPMF n m).toOuterMeasure
          {assign | assign idx = i₀ ∧
            4 * k ≤ (B.filter (fun j => assign j = i₀)).card}).toReal := by
      intro v
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
      let eSwap : (Fin n → Fin m) ≃ (Fin n → Fin m) :=
        { toFun := fun a j => if j = idx then Equiv.swap v i₀ (a idx) else a j
          invFun := fun a j => if j = idx then Equiv.swap v i₀ (a idx) else a j
          left_inv := fun a => by ext j; by_cases h : j = idx <;> simp [h]
          right_inv := fun a => by ext j; by_cases h : j = idx <;> simp [h] }
      rw [← Equiv.sum_comp eSwap]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpmf_eq : partitionPMF n m (eSwap a) = partitionPMF n m a := by
        rw [partitionPMF_apply, partitionPMF_apply]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [uniformOfFintype_apply]
      have hfilt_eq : B.filter (fun j => eSwap a j = i₀) = B.filter (fun j => a j = i₀) := by
        ext j; simp only [Finset.mem_filter]
        refine and_congr_right fun hjB => ?_
        have hne : j ≠ idx := fun h => hidx_not_B (h ▸ hjB)
        simp [eSwap, hne]
      have hmem_iff : (eSwap a ∈ {assign : Fin n → Fin m |
            assign idx = v ∧ 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}) ↔
          (a ∈ {assign : Fin n → Fin m |
            assign idx = i₀ ∧ 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}) := by
        simp only [Set.mem_ofPred_eq, hfilt_eq]
        refine and_congr_left fun _ => ?_
        have heSwap_idx : eSwap a idx = Equiv.swap v i₀ (a idx) := by
          change (if idx = idx then Equiv.swap v i₀ (a idx) else a idx) = _
          simp
        rw [heSwap_idx]
        constructor
        · intro h; have := congrArg (Equiv.swap v i₀) h; simpa using this
        · intro h; rw [h]; simp
      by_cases ha : a ∈ {assign : Fin n → Fin m |
          assign idx = i₀ ∧ 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}
      · rw [ite_eq_left (hmem_iff.mpr ha), ite_eq_left ha, hpmf_eq]
      · rw [ite_eq_right (fun h => ha (hmem_iff.mp h)), ite_eq_right ha]
    have htotal : ((partitionPMF n m).toOuterMeasure
        {assign | 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}).toReal =
        (m : ℝ) * ((partitionPMF n m).toOuterMeasure
          {assign | assign idx = i₀ ∧
            4 * k ≤ (B.filter (fun j => assign j = i₀)).card}).toReal := by
      have hsum_v : ∑ v : Fin m, ((partitionPMF n m).toOuterMeasure
          {assign | assign idx = v ∧ 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}).toReal =
          ((partitionPMF n m).toOuterMeasure
            {assign | 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}).toReal := by
        simp_rw [toOuterMeasure_apply_toReal]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : 4 * k ≤ (B.filter (fun j => a j = i₀)).card
        · rw [ite_eq_left (show a ∈ {assign : Fin n → Fin m |
              4 * k ≤ (B.filter (fun j => assign j = i₀)).card} from ha),
            Finset.sum_eq_single (a idx)]
          · rw [ite_eq_left (show a ∈ {assign : Fin n → Fin m |
              assign idx = a idx ∧
                4 * k ≤ (B.filter (fun j => assign j = i₀)).card} from ⟨rfl, ha⟩)]
          · intro v _ hne; rw [ite_eq_right (fun h => hne h.1.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right (show a ∉ {assign : Fin n → Fin m |
              4 * k ≤ (B.filter (fun j => assign j = i₀)).card} from ha)]
          refine Finset.sum_eq_zero fun v _ => ?_
          rw [ite_eq_right (fun h => ha h.2)]
      rw [← hsum_v]
      simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    rw [htotal]
    field_simp [hm_ne]
  simp_rw [hper_i0]
  calc ∑ i₀ : Fin m, (1 / (m : ℝ)) * ((partitionPMF n m).toOuterMeasure
          {assign | 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}).toReal
      ≤ ∑ _i₀ : Fin m, (1 / (m : ℝ)) * Real.exp (-(9 * (k : ℝ) / 5)) :=
        Finset.sum_le_sum fun i₀ _ =>
          mul_le_mul_of_nonneg_left (partition_bin_load_tail B hB_card hm i₀) (by positivity)
    _ = Real.exp (-(9 * (k : ℝ) / 5)) := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_ne]

/-- **Lemma (Sparse approximation)** (`main.tex:419-428`):
For any sparse input (`IsSparseInput f order.toFinset k`) in non-increasing order of `f({e})`
with `f ∅ = 0`, `2 ≤ k`, `0 < ε ≤ 1`, and `m ≥ √(n / k)`, Algorithm 7 returns a
`(1/2 - ε)`-approximation of cardinality at most `k` with probability at least
`1 - k * exp (-9k / 5)` (and in particular at least `1 - exp (-4k / 5)`). -/
theorem sparseTwoRoundAlg_approx_prob {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : f ∅ = 0)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {order : List α} (horder : order.Nodup)
    (hsorted : order.Pairwise (fun a b => f {b} ≤ f {a}))
    (hsparse : IsSparseInput f order.toFinset k)
    (hm : Real.sqrt ((order.length : ℝ) / (k : ℝ)) ≤ (m : ℝ)) :
    1 - (k : ℝ) * Real.exp (-(9 * (k : ℝ) / 5)) ≤
      ((partitionPMF order.length m).toOuterMeasure
        {assign | let G := sparseTwoRoundAlg f k ε order assign
                  G.card ≤ k ∧ (1 / 2 - ε) * optVal f order.toFinset k ≤ f G}).toReal := by
  set n := order.length
  set V := order.toFinset
  set E : Set (Fin n → Fin m) :=
    {assign | let G := sparseTwoRoundAlg f k ε order assign
              G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G}
  have hcompl := toOuterMeasure_toReal_add_compl (partitionPMF n m) E
  suffices hbad : ((partitionPMF n m).toOuterMeasure Eᶜ).toReal ≤
      (k : ℝ) * Real.exp (-(9 * (k : ℝ) / 5)) by linarith
  obtain ⟨O, hOV, hOk, hOf⟩ := exists_optSet f V k
  let O_idx : Finset (Fin n) := Finset.univ.filter fun idx : Fin n =>
    order[idx] ∈ O ∧ order[idx] ∈ largeElems f V k
  have hO_idx_card : O_idx.card ≤ k := by
    have hinj : Function.Injective (fun idx : Fin n => order[idx]) := fun a b hab =>
      Fin.ext ((List.Nodup.getElem_inj_iff horder).mp hab)
    rw [← Finset.card_image_of_injective O_idx hinj]
    have hsub : O_idx.image (fun idx : Fin n => order[idx]) ⊆ O := by
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hidx).2.1
    exact (Finset.card_le_card hsub).trans hOk
  have hbad_sub : Eᶜ ⊆ ⋃ idx ∈ O_idx,
      {assign | order[idx] ∉ sparseCentralInput k order assign} := by
    intro assign hnot
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq] at hnot
    by_contra hall
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, not_exists, not_and,
      not_not] at hall
    apply hnot
    refine sparseTwoRoundAlg_approx_of_optLarge_subset hf hmono hf0 hk hε0 hε1 hOk hOf ?_
    intro o hoO hoBig
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hOV hoO))
    refine hall ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoO, ?_⟩)
    exact mem_largeElems.mpr ⟨hOV hoO, hoBig⟩
  have h1 := (partitionPMF n m).toOuterMeasure.mono hbad_sub
  have h2 := MeasureTheory.measure_biUnion_finset_le (μ := (partitionPMF n m).toOuterMeasure)
    O_idx (fun idx => {assign | order[idx] ∉ sparseCentralInput k order assign})
  have h3 := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun _ _ => toOuterMeasure_ne_top _ _) (h1.trans h2)
  rw [ENNReal.toReal_sum (fun _ _ => toOuterMeasure_ne_top _ _)] at h3
  calc ((partitionPMF n m).toOuterMeasure Eᶜ).toReal
      ≤ ∑ idx ∈ O_idx, ((partitionPMF n m).toOuterMeasure
          {assign | order[idx] ∉ sparseCentralInput k order assign}).toReal := h3
    _ ≤ ∑ _idx ∈ O_idx, Real.exp (-(9 * (k : ℝ) / 5)) :=
        Finset.sum_le_sum fun idx hidx =>
          sparse_single_elem_miss_le horder hsorted hsparse hm idx
            (Finset.mem_filter.mp hidx).2.2
    _ = (O_idx.card : ℝ) * Real.exp (-(9 * (k : ℝ) / 5)) := by simp
    _ ≤ (k : ℝ) * Real.exp (-(9 * (k : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hO_idx_card) (Real.exp_pos _).le

/-- Balls-and-bins bound (`main.tex:427`): with probability at least `1 - m * exp (-9k / 5)`,
EVERY large element of a sparse input is received by the central machine `C` in Algorithm 7. -/
theorem sparseTwoRound_allLarge_prob {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    {f : Finset α → ℝ} {k : ℕ} {order : List α} (horder : order.Nodup)
    (hsorted : order.Pairwise (fun a b => f {b} ≤ f {a}))
    (hsparse : IsSparseInput f order.toFinset k)
    (hm : Real.sqrt ((order.length : ℝ) / (k : ℝ)) ≤ (m : ℝ)) :
    1 - (m : ℝ) * Real.exp (-(9 * (k : ℝ) / 5)) ≤
      ((partitionPMF order.length m).toOuterMeasure
        {assign | ∀ e ∈ largeElems f order.toFinset k,
          e ∈ sparseCentralInput k order assign}).toReal := by
  set n := order.length
  set V := order.toFinset
  set E : Set (Fin n → Fin m) :=
    {assign | ∀ e ∈ largeElems f V k, e ∈ sparseCentralInput k order assign}
  have hcompl := toOuterMeasure_toReal_add_compl (partitionPMF n m) E
  suffices hbad : ((partitionPMF n m).toOuterMeasure Eᶜ).toReal ≤
      (m : ℝ) * Real.exp (-(9 * (k : ℝ) / 5)) by linarith
  let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n => order[j] ∈ largeElems f V k
  have hB_card : (B.card : ℝ) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) := by
    have hinj : Function.Injective (fun j : Fin n => order[j]) := fun a b hab =>
      Fin.ext ((List.Nodup.getElem_inj_iff horder).mp hab)
    have hle : B.card ≤ (largeElems f V k).card := by
      rw [← Finset.card_image_of_injective B hinj]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hj).2
    have hV_card : V.card = n := List.toFinset_card_of_nodup horder
    exact (by exact_mod_cast hle : (B.card : ℝ) ≤ ((largeElems f V k).card : ℝ)).trans
      (by rw [← hV_card]; exact hsparse.card_le)
  have hbad_sub : Eᶜ ⊆ ⋃ i₀ ∈ (Finset.univ : Finset (Fin m)),
      {assign | 4 * k ≤ (B.filter (fun j => assign j = i₀)).card} := by
    intro assign hnot
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hnot
    obtain ⟨e, heL, heS⟩ := hnot
    have heV : e ∈ V := (mem_largeElems.mp heL).1
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp heV)
    refine Set.mem_biUnion (Finset.mem_univ (assign ⟨idx, hidx⟩)) ?_
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    apply heS
    unfold sparseCentralInput
    rw [List.mem_flatMap]
    refine ⟨assign ⟨idx, hidx⟩, List.mem_finRange _, ?_⟩
    let L := (List.finRange n).filter (fun j => decide (assign j = assign ⟨idx, hidx⟩))
    have hidx_L : ⟨idx, hidx⟩ ∈ L := List.mem_filter.mpr ⟨List.mem_finRange _, by simp⟩
    obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.mem_iff_getElem.mp hidx_L
    have hpos_lt_4k : pos < 4 * k := by
      have hpw : L.Pairwise (· < ·) := (List.pairwise_lt_finRange n).sublist List.filter_sublist
      have htake_nodup : (L.take pos).Nodup :=
        ((List.nodup_finRange n).sublist List.filter_sublist).sublist (List.take_sublist _ _)
      have hlen_eq : pos = (L.take pos).toFinset.card := by
        rw [List.toFinset_card_of_nodup htake_nodup, List.length_take, Nat.min_eq_left hpos_lt.le]
      rw [hlen_eq]
      refine lt_of_le_of_lt (Finset.card_le_card ?_) hlt
      intro j hj
      have hj_take : j ∈ L.take pos := List.mem_toFinset.mp hj
      obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hj_take
      have hq_pos : q < pos := by
        rw [List.length_take, Nat.min_eq_left hpos_lt.le] at hq_lt; exact hq_lt
      have hq_L : L[q]'(hq_pos.trans hpos_lt) = j := by simpa [List.getElem_take] using hq_eq
      rw [List.pairwise_iff_getElem] at hpw
      have hj_lt_fin : j < ⟨idx, hidx⟩ :=
        hq_L ▸ hpos_eq ▸ hpw q pos (hq_pos.trans hpos_lt) hpos_lt hq_pos
      have hj_lt : j.1 < idx := hj_lt_fin
      rw [List.pairwise_iff_getElem] at hsorted
      have hge : f {order[idx]'hidx} ≤ f {order[j]} := hsorted j.1 idx j.2 hidx hj_lt
      have hj_large : order[j] ∈ largeElems f V k := by
        have hbig : optVal f V k / (2 * (k : ℝ)) ≤ f {order[idx]'hidx} := (mem_largeElems.mp heL).2
        exact mem_largeElems.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem j.2), hbig.trans hge⟩
      have hj_asgn : assign j = assign ⟨idx, hidx⟩ := by
        simpa [L] using (List.mem_filter.mp (List.mem_of_mem_take hj_take)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_large⟩, hj_asgn⟩
    rw [machineSublist_eq, ← List.map_take]
    refine List.mem_map.mpr ⟨⟨idx, hidx⟩, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨pos, by rw [List.length_take]; exact lt_min hpos_lt_4k hpos_lt,
      by rw [List.getElem_take]; exact hpos_eq⟩
  have h1 := (partitionPMF n m).toOuterMeasure.mono hbad_sub
  have h2 := MeasureTheory.measure_biUnion_finset_le (μ := (partitionPMF n m).toOuterMeasure)
    (Finset.univ : Finset (Fin m))
    (fun i₀ => {assign | 4 * k ≤ (B.filter (fun j => assign j = i₀)).card})
  have h3 := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun _ _ => toOuterMeasure_ne_top _ _) (h1.trans h2)
  rw [ENNReal.toReal_sum (fun _ _ => toOuterMeasure_ne_top _ _)] at h3
  calc ((partitionPMF n m).toOuterMeasure Eᶜ).toReal
      ≤ ∑ i₀ : Fin m, ((partitionPMF n m).toOuterMeasure
          {assign | 4 * k ≤ (B.filter (fun j => assign j = i₀)).card}).toReal := h3
    _ ≤ ∑ _i₀ : Fin m, Real.exp (-(9 * (k : ℝ) / 5)) :=
        Finset.sum_le_sum fun i₀ _ => partition_bin_load_tail B hB_card hm i₀
    _ = (m : ℝ) * Real.exp (-(9 * (k : ℝ) / 5)) := by simp

/-! ## Combined 2-round `(1/2 - ε)`-approximation (`main.tex:432-434`) -/

/-- **Combined 2-round algorithm** (`main.tex:432-434`):
Runs Algorithm 6 (`denseTwoRoundAlg`) and Algorithm 7 (`sparseTwoRoundAlg`) in parallel and
returns the solution with larger objective value. -/
noncomputable def combinedTwoRoundAlg {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (order : List α)
    (bits : Fin order.length → Bool) (assign : Fin order.length → Fin m) : Finset α :=
  let G_dense := denseTwoRoundAlg f k ε (sampledSublist order bits) (machineSublist order assign)
  let G_sparse := sparseTwoRoundAlg f k ε order assign
  @ite _ (f G_sparse ≤ f G_dense) (Classical.dec _) G_dense G_sparse

/-- **Theorem (Combined 2-round `(1/2 - ε)`-approximation)** (`main.tex:432-434`):
Running Algorithms 6 and 7 in parallel returns a set `G` with `|G| ≤ k` and
`f G ≥ (1/2 - ε) * OPT` with probability at least `1 - exp (-4k / 5)` for EVERY monotone
submodular input (`f ∅ = 0`, `2 ≤ k`, `0 < ε ≤ 1`, `m ≥ √(n / k)`). -/
theorem combinedTwoRoundAlg_approx_prob {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : f ∅ = 0)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {order : List α} (horder : order.Nodup)
    (hsorted : order.Pairwise (fun a b => f {b} ≤ f {a}))
    (hm : Real.sqrt ((order.length : ℝ) / (k : ℝ)) ≤ (m : ℝ)) :
    1 - Real.exp (-(4 * (k : ℝ) / 5)) ≤
      ((partitionAndSamplePMF order.length k m).toOuterMeasure
        {p | let G := combinedTwoRoundAlg f k ε order p.1 p.2
             G.card ≤ k ∧ (1 / 2 - ε) * optVal f order.toFinset k ≤ f G}).toReal := by
  set n := order.length
  set V := order.toFinset
  have hcomb_card : ∀ (bits : Fin n → Bool) (assign : Fin n → Fin m),
      (combinedTwoRoundAlg f k ε order bits assign).card ≤ k := by
    intro bits assign
    unfold combinedTwoRoundAlg; dsimp only
    split_ifs
    · exact card_denseTwoRoundAlg_le f k ε _ _
    · unfold sparseTwoRoundAlg
      refine card_bestOfList_le f fun G hG => ?_
      rw [List.mem_map] at hG; obtain ⟨_, _, rfl⟩ := hG
      exact card_thresholdGreedy_le f _ (by simp) _
  have hcomb_ge_dense : ∀ (bits : Fin n → Bool) (assign : Fin n → Fin m),
      f (denseTwoRoundAlg f k ε (sampledSublist order bits) (machineSublist order assign)) ≤
        f (combinedTwoRoundAlg f k ε order bits assign) := by
    intro bits assign; unfold combinedTwoRoundAlg; dsimp only
    split_ifs with h
    · exact le_rfl
    · linarith
  have hcomb_ge_sparse : ∀ (bits : Fin n → Bool) (assign : Fin n → Fin m),
      f (sparseTwoRoundAlg f k ε order assign) ≤
        f (combinedTwoRoundAlg f k ε order bits assign) := by
    intro bits assign; unfold combinedTwoRoundAlg; dsimp only
    split_ifs with h
    · exact h
    · exact le_rfl
  rcases isDenseInput_or_isSparseInput f V k with hdense | hsparse
  · have hprob := denseTwoRoundAlg_approx_prob (m := m) hf hmono hf0 hk hε0 hε1 horder hdense
    have hsub : {p : (Fin n → Bool) × (Fin n → Fin m) |
        let G := denseTwoRoundAlg f k ε (sampledSublist order p.1) (machineSublist order p.2)
        G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G} ⊆
        {p | let G := combinedTwoRoundAlg f k ε order p.1 p.2
             G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G} :=
      fun p hp => ⟨hcomb_card p.1 p.2, hp.2.trans (hcomb_ge_dense p.1 p.2)⟩
    have hexp : Real.exp (-(4 * (k : ℝ))) ≤ Real.exp (-(4 * (k : ℝ) / 5)) :=
      Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact (by linarith : 1 - Real.exp (-(4 * (k : ℝ) / 5)) ≤ 1 - Real.exp (-(4 * (k : ℝ)))).trans
      (hprob.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((partitionAndSamplePMF n k m).toOuterMeasure.mono hsub)))
  · have hprob := sparseTwoRoundAlg_approx_prob (m := m) hf hmono hf0 hk hε0 hε1 horder hsorted
      hsparse hm
    have hk_exp : (k : ℝ) * Real.exp (-(9 * (k : ℝ) / 5)) ≤ Real.exp (-(4 * (k : ℝ) / 5)) := by
      have hk_le_exp : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
      calc (k : ℝ) * Real.exp (-(9 * (k : ℝ) / 5))
          ≤ Real.exp (k : ℝ) * Real.exp (-(9 * (k : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_right hk_le_exp (Real.exp_pos _).le
        _ = Real.exp (-(4 * (k : ℝ) / 5)) := by rw [← Real.exp_add]; congr 1; ring
    have hmarg : ((partitionPMF n m).toOuterMeasure
        {assign | let G := sparseTwoRoundAlg f k ε order assign
                  G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G}).toReal =
        ((partitionAndSamplePMF n k m).toOuterMeasure
          {p | let G := sparseTwoRoundAlg f k ε order p.2
               G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G}).toReal := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun assign _ => ?_
      by_cases ha : let G := sparseTwoRoundAlg f k ε order assign
          G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G
      · rw [ite_eq_left (show assign ∈ {a : Fin n → Fin m |
            let G := sparseTwoRoundAlg f k ε order a
            G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G} from ha)]
        have hmem : ∀ bits : Fin n → Bool,
            (bits, assign) ∈ {p : (Fin n → Bool) × (Fin n → Fin m) |
              let G := sparseTwoRoundAlg f k ε order p.2
              G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G} := fun _ => ha
        have hrow : ∑ bits : Fin n → Bool,
            (@ite _ ((bits, assign) ∈ {p : (Fin n → Bool) × (Fin n → Fin m) |
              let G := sparseTwoRoundAlg f k ε order p.2
              G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G}) (Classical.propDecidable _)
              ((partitionAndSamplePMF n k m (bits, assign)).toReal) 0) =
            ∑ bits : Fin n → Bool,
              (samplePMF n k bits).toReal * (partitionPMF n m assign).toReal :=
          Finset.sum_congr rfl fun bits _ => by
            rw [ite_eq_left (hmem bits), partitionAndSamplePMF_apply_toReal]
        rw [hrow, ← Finset.sum_mul, sum_toReal (samplePMF n k), one_mul]
      · rw [ite_eq_right (show assign ∉ {a : Fin n → Fin m |
            let G := sparseTwoRoundAlg f k ε order a
            G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G} from ha)]
        have hmem : ∀ bits : Fin n → Bool,
            (bits, assign) ∉ {p : (Fin n → Bool) × (Fin n → Fin m) |
              let G := sparseTwoRoundAlg f k ε order p.2
              G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G} := fun _ => ha
        refine (Finset.sum_eq_zero fun bits _ => by rw [ite_eq_right (hmem bits)]).symm
    have hsub : {p : (Fin n → Bool) × (Fin n → Fin m) |
        let G := sparseTwoRoundAlg f k ε order p.2
        G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G} ⊆
        {p | let G := combinedTwoRoundAlg f k ε order p.1 p.2
             G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G} :=
      fun p hp => ⟨hcomb_card p.1 p.2, hp.2.trans (hcomb_ge_sparse p.1 p.2)⟩
    have hle_exp : 1 - Real.exp (-(4 * (k : ℝ) / 5)) ≤
        1 - (k : ℝ) * Real.exp (-(9 * (k : ℝ) / 5)) := by linarith
    exact hle_exp.trans
      ((hmarg ▸ hprob).trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((partitionAndSamplePMF n k m).toOuterMeasure.mono hsub)))

end Papers.arxiv_1810_01489
