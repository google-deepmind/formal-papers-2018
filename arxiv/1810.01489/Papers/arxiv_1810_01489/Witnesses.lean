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

public import Papers.arxiv_1810_01489.Approximation
public import Papers.arxiv_1810_01489.Auxiliary
public import Papers.arxiv_1810_01489.DenseUnknownOpt
public import Papers.arxiv_1810_01489.MemoryAnalysis
public import Papers.arxiv_1810_01489.Optimality
public import Papers.arxiv_1810_01489.SparseUnknownOpt
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses

This module verifies that the hypotheses of the main theorems formalized for Liu and Vondrak,
*Submodular Optimization in the MapReduce Model* (`arXiv:1810.01489`) are jointly satisfiable
on concrete, non-degenerate mathematical instances (strictly submodular non-constant functions on
`Fin 6` with `k = 2`, `m = 2`, `t = 2`, `ε = 1 / 4`, both dense and sparse inputs, a concrete
non-increasing threshold schedule, two independent fair Bernoulli trials, and a non-constant
symmetric random-walk martingale on `Bool`).

## Main definitions

* `Papers.arxiv_1810_01489.denseCapObj`: strictly submodular capped-cardinality objective
  `S ↦ min |S| 3` on `Fin 6`.
* `Papers.arxiv_1810_01489.sparseSpikeObj`: strictly submodular sparse objective
  `S ↦ 10 · 1_{0 ∈ S} + min |S \ {0}| 1` on `Fin 6`.

## Main results

* `Papers.arxiv_1810_01489.witness_dense_main_theorems`: joint instantiation of
  `twoRoundHalfAlg_approx`, `multiRoundAlg_approx`, `memory_use_two_round_with_guess`,
  `memory_use_two_round_total`, `memory_use_multi_round`, `denseTwoRoundAlg_approx_prob`,
  `denseTwoRoundAlg_memory_prob`, and `combinedTwoRoundAlg_approx_prob` on `denseCapObj`.
* `Papers.arxiv_1810_01489.witness_sparse_main_theorems`: joint instantiation of
  `sparseTwoRoundSentCard_le`, `sparseTwoRoundAlg_approx_prob`,
  `sparseTwoRound_allLarge_prob`, and `combinedTwoRoundAlg_approx_prob` on `sparseSpikeObj`.
* `Papers.arxiv_1810_01489.witness_threshold_optimality`: joint instantiation of
  `threshold_optimality_finite` and `threshold_optimality` at `t = 2`, `vstar = 1`,
  `α = ![2 / 3, 1 / 3]`.
* `Papers.arxiv_1810_01489.witness_chernoff_two_coins` and
  `Papers.arxiv_1810_01489.witness_azuma_submartingale`: joint instantiations of
  `chernoff_upper_tail` and `azuma_submartingale_lower_tail`.
-/

public section

namespace Papers.arxiv_1810_01489

open Cslib.Algorithms.Lean.Submodular Cslib.Probability.PMF MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ## Concrete strictly submodular dense and sparse instances on `Fin 6` -/

/-- Strictly submodular capped-cardinality function `S ↦ min |S| 3` on `Fin 6`
(dense for `k = 2`). -/
def denseCapObj (S : Finset (Fin 6)) : ℝ :=
  min (S.card : ℝ) 3

private theorem denseCapObj_empty : denseCapObj ∅ = 0 := by
  simp [denseCapObj]

private theorem denseCapObj_monotone : Monotone denseCapObj := by
  intro A B hAB
  unfold denseCapObj
  exact min_le_min_right 3 (by exact_mod_cast Finset.card_le_card hAB)

private theorem denseCapObj_isSubmodular : IsSubmodular denseCapObj := by
  intro A B
  unfold denseCapObj
  have hcard : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  have hA : (A.card : ℝ) ≤ ((A ∪ B).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.subset_union_left
  have hB : (B.card : ℝ) ≤ ((A ∪ B).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.subset_union_right
  have hiA : ((A ∩ B).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hiB : ((A ∩ B).card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  rcases le_total ((A ∪ B).card : ℝ) 3 with hu | hu <;>
    rcases le_total ((A ∩ B).card : ℝ) 3 with hi | hi <;>
    rcases le_total (A.card : ℝ) 3 with ha | ha <;>
    rcases le_total (B.card : ℝ) 3 with hb | hb <;>
    simp only [min_eq_left, min_eq_right, hu, hi, ha, hb] <;> linarith

private theorem denseCapObj_optVal : optVal denseCapObj Finset.univ 2 = 2 := by
  apply le_antisymm
  · refine optVal_le fun S _ hS => ?_
    unfold denseCapObj
    have hS' : (S.card : ℝ) ≤ 2 := by exact_mod_cast hS
    exact (min_le_left _ _).trans hS'
  · have hval : denseCapObj ({0, 1} : Finset (Fin 6)) = 2 := by unfold denseCapObj; norm_num
    have hcard : ({0, 1} : Finset (Fin 6)).card ≤ 2 := by decide
    exact hval ▸ le_optVal (Finset.subset_univ _) hcard

/-- Strictly submodular sparse function `S ↦ 10 · 1_{0 ∈ S} + min |S \ {0}| 1` on `Fin 6`
(sparse for `k = 2`: only element `0` is large). -/
def sparseSpikeObj (S : Finset (Fin 6)) : ℝ :=
  (if (0 : Fin 6) ∈ S then (10 : ℝ) else 0) + min ((S.erase 0).card : ℝ) 1

private theorem sparseSpikeObj_empty : sparseSpikeObj ∅ = 0 := by
  simp [sparseSpikeObj]

private theorem sparseSpikeObj_monotone : Monotone sparseSpikeObj := by
  intro A B hAB
  unfold sparseSpikeObj
  refine add_le_add ?_ ?_
  · split_ifs with hA hB
    · exact le_rfl
    · exact absurd (hAB hA) hB
    · norm_num
    · exact le_rfl
  · exact min_le_min_right 1
      (by exact_mod_cast Finset.card_le_card (Finset.erase_subset_erase 0 hAB))

private theorem sparseSpikeObj_isSubmodular : IsSubmodular sparseSpikeObj := by
  intro A B
  unfold sparseSpikeObj
  have h0 : (if (0 : Fin 6) ∈ A ∪ B then (10 : ℝ) else 0) +
      (if (0 : Fin 6) ∈ A ∩ B then (10 : ℝ) else 0) =
      (if (0 : Fin 6) ∈ A then (10 : ℝ) else 0) + (if (0 : Fin 6) ∈ B then (10 : ℝ) else 0) := by
    by_cases hA : (0 : Fin 6) ∈ A <;> by_cases hB : (0 : Fin 6) ∈ B <;> simp [hA, hB]
  have hAu : (A ∪ B).erase 0 = A.erase 0 ∪ B.erase 0 := by ext x; simp; tauto
  have hAi : (A ∩ B).erase 0 = A.erase 0 ∩ B.erase 0 := by ext x; simp; tauto
  have hcard : (((A ∪ B).erase 0).card : ℝ) + (((A ∩ B).erase 0).card : ℝ) =
      ((A.erase 0).card : ℝ) + ((B.erase 0).card : ℝ) := by
    rw [hAu, hAi]
    exact_mod_cast Finset.card_union_add_card_inter (A.erase 0) (B.erase 0)
  have hA : ((A.erase 0).card : ℝ) ≤ (((A ∪ B).erase 0).card : ℝ) := by
    rw [hAu]; exact_mod_cast Finset.card_le_card Finset.subset_union_left
  have hB : ((B.erase 0).card : ℝ) ≤ (((A ∪ B).erase 0).card : ℝ) := by
    rw [hAu]; exact_mod_cast Finset.card_le_card Finset.subset_union_right
  have hiA : (((A ∩ B).erase 0).card : ℝ) ≤ ((A.erase 0).card : ℝ) := by
    rw [hAi]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hiB : (((A ∩ B).erase 0).card : ℝ) ≤ ((B.erase 0).card : ℝ) := by
    rw [hAi]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hmin : min (((A ∪ B).erase 0).card : ℝ) 1 + min (((A ∩ B).erase 0).card : ℝ) 1 ≤
      min ((A.erase 0).card : ℝ) 1 + min ((B.erase 0).card : ℝ) 1 := by
    rcases le_total (((A ∪ B).erase 0).card : ℝ) 1 with hu | hu <;>
      rcases le_total (((A ∩ B).erase 0).card : ℝ) 1 with hi | hi <;>
      rcases le_total ((A.erase 0).card : ℝ) 1 with ha | ha <;>
      rcases le_total ((B.erase 0).card : ℝ) 1 with hb | hb <;>
      simp only [min_eq_left, min_eq_right, hu, hi, ha, hb] <;> linarith
  linarith

private theorem sparseSpikeObj_optVal : optVal sparseSpikeObj Finset.univ 2 = 11 := by
  apply le_antisymm
  · refine optVal_le fun S _ _ => ?_
    unfold sparseSpikeObj
    have h1 : (if (0 : Fin 6) ∈ S then (10 : ℝ) else 0) ≤ 10 := by split_ifs <;> norm_num
    have h2 : min ((S.erase 0).card : ℝ) 1 ≤ 1 := min_le_right _ _
    linarith
  · have hval : sparseSpikeObj ({0, 1} : Finset (Fin 6)) = 11 := by
      unfold sparseSpikeObj
      have h0 : (0 : Fin 6) ∈ ({0, 1} : Finset (Fin 6)) := by decide
      have he : (({0, 1} : Finset (Fin 6)).erase 0).card = 1 := by decide
      rw [ite_eq_left h0, he]
      norm_num
    have hcard : ({0, 1} : Finset (Fin 6)).card ≤ 2 := by decide
    exact hval ▸ le_optVal (Finset.subset_univ _) hcard

private theorem dense_order_props :
    let order := List.finRange 6
    order.Nodup ∧ order.toFinset = Finset.univ ∧
      order.Pairwise (fun a b => denseCapObj {b} ≤ denseCapObj {a}) := by
  refine ⟨List.nodup_finRange 6, ?_, ?_⟩
  · ext x; simp
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    unfold denseCapObj
    simp

private theorem sparse_order_props :
    let order := List.finRange 6
    order.Nodup ∧ order.toFinset = Finset.univ ∧
      order.Pairwise (fun a b => sparseSpikeObj {b} ≤ sparseSpikeObj {a}) := by
  refine ⟨List.nodup_finRange 6, ?_, ?_⟩
  · ext x; simp
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < 6 := by simpa using hi
    have hj' : j < 6 := by simpa using hj
    have hgi : (List.finRange 6)[i]'hi = ⟨i, hi'⟩ := by simp
    have hgj : (List.finRange 6)[j]'hj = ⟨j, hj'⟩ := by simp
    rw [hgi, hgj]
    unfold sparseSpikeObj
    have hj0 : (⟨j, hj'⟩ : Fin 6) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hnot : (0 : Fin 6) ∉ ({⟨j, hj'⟩} : Finset (Fin 6)) := by simp [Ne.symm hj0]
    rw [ite_eq_right hnot, zero_add]
    have hcard_j : (({⟨j, hj'⟩} : Finset (Fin 6)).erase 0).card = 1 := by
      rw [Finset.erase_eq_of_notMem hnot, Finset.card_singleton]
    rw [hcard_j]
    by_cases hi0 : i = 0
    · subst hi0
      have hmem : (0 : Fin 6) ∈ ({⟨0, hi'⟩} : Finset (Fin 6)) := by simp
      rw [ite_eq_left hmem]
      have hnn : 0 ≤ min ((({⟨0, hi'⟩} : Finset (Fin 6)).erase 0).card : ℝ) 1 :=
        le_min (Nat.cast_nonneg _) zero_le_one
      norm_num at hnn ⊢
    · have hi0' : (⟨i, hi'⟩ : Fin 6) ≠ 0 := fun h => hi0 (congrArg Fin.val h)
      have hnot_i : (0 : Fin 6) ∉ ({⟨i, hi'⟩} : Finset (Fin 6)) := by simp [Ne.symm hi0']
      rw [ite_eq_right hnot_i, zero_add, Finset.erase_eq_of_notMem hnot_i, Finset.card_singleton]

/-- Joint non-vacuity witness for all dense-input, 2-round, and `t`-round approximation and
memory theorems (`twoRoundHalfAlg_approx`, `multiRoundAlg_approx`,
`memory_use_two_round_with_guess`, `memory_use_two_round_total`, `memory_use_multi_round`,
`denseTwoRoundAlg_approx_prob`, `denseTwoRoundAlg_memory_prob`,
`combinedTwoRoundAlg_approx_prob`) on the concrete strictly submodular function `denseCapObj`
on `Fin 6` with `k = 2`, `m = 2`, `t = 2`, `ε = 1 / 4`. -/
theorem witness_dense_main_theorems :
    let order := List.finRange 6
    let assign0 : Fin order.length → Fin 2 := fun i => ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
    let machines : Fin 2 → List (Fin 6) := machineSublist order assign0
    let G2 := twoRoundHalfAlg denseCapObj Finset.univ 2 [0, 3] machines
    let Gt := multiRoundAlg denseCapObj Finset.univ 2 2 (fun _ => [0, 3]) (fun _ => machines)
    G2.card ≤ 2 ∧ (1 / 2 : ℝ) * optVal denseCapObj Finset.univ 2 ≤ denseCapObj G2 ∧
    Gt.card ≤ 2 ∧
      (1 - (1 - 1 / ((2 : ℝ) + 1)) ^ 2) * optVal denseCapObj Finset.univ 2 ≤ denseCapObj Gt ∧
    1 - Real.exp (-((2 - Real.log 2) * (2 : ℝ))) ≤
      ((partitionAndSamplePMF order.length 2 2).toOuterMeasure
        {p | ((roundStageCentralInput denseCapObj 2 (1 / 2) ∅ (sampledSublist order p.1)
          (machineSublist order p.2)).length : ℝ) ≤
          Real.sqrt ((order.length : ℝ) * (2 : ℝ))}).toReal ∧
    1 - Real.exp (-((2 - Real.log 2) * (2 : ℝ))) - Real.exp (-((2 : ℝ) / 12)) ≤
      ((partitionAndSamplePMF order.length 2 2).toOuterMeasure
        {p | ((sampledSublist order p.1).length +
          (roundStageCentralInput denseCapObj 2 (1 / 2) ∅ (sampledSublist order p.1)
            (machineSublist order p.2)).length : ℝ) ≤
          6 * Real.sqrt ((order.length : ℝ) * (2 : ℝ))}).toReal ∧
    1 - (2 : ℝ) * Real.exp (-((2 - Real.log 2) * (2 : ℝ))) ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin 2 => samplePMF order.length 2)).toOuterMeasure
        {bitsSeq | ∀ ℓ : Fin 2,
          let samples : ℕ → List (Fin 6) := fun j =>
            if hj : j < 2 then sampledSublist order (bitsSeq ⟨j, hj⟩) else []
          let machs : ℕ → Fin 2 → List (Fin 6) := fun _ => machineSublist order assign0
          let G_prev := multiRoundAlgLoop denseCapObj 2 (fun _ => (1 / 2 : ℝ)) samples machs ℓ.1
          ((roundStageCentralInput denseCapObj 2 (1 / 2) G_prev
            (sampledSublist order (bitsSeq ℓ)) (machs ℓ.1)).length : ℝ) ≤
            Real.sqrt ((order.length : ℝ) * (2 : ℝ))}).toReal ∧
    1 - Real.exp (-(4 * (2 : ℝ))) ≤
      ((partitionAndSamplePMF order.length 2 2).toOuterMeasure
        {p | let G := denseTwoRoundAlg denseCapObj 2 (1 / 4) (sampledSublist order p.1)
               (machineSublist order p.2)
             G.card ≤ 2 ∧ (1 / 2 - 1 / 4) * optVal denseCapObj order.toFinset 2 ≤
               denseCapObj G}).toReal ∧
    1 - Real.exp (-(4 * (2 : ℝ))) -
        (numGuesses 2 (1 / 4) : ℝ) * Real.exp (-((2 - Real.log 2) * (2 : ℝ))) ≤
      ((partitionAndSamplePMF order.length 2 2).toOuterMeasure
        {p | (denseTwoRoundSentCard denseCapObj 2 (1 / 4) (sampledSublist order p.1)
          (machineSublist order p.2) : ℝ) ≤
          3 * (numGuesses 2 (1 / 4) : ℝ) * Real.sqrt ((order.length : ℝ) * (2 : ℝ))}).toReal ∧
    1 - Real.exp (-(4 * (2 : ℝ) / 5)) ≤
      ((partitionAndSamplePMF order.length 2 2).toOuterMeasure
        {p | let G := combinedTwoRoundAlg denseCapObj 2 (1 / 4) order p.1 p.2
             G.card ≤ 2 ∧ (1 / 2 - 1 / 4) * optVal denseCapObj order.toFinset 2 ≤
               denseCapObj G}).toReal := by
  have hord := dense_order_props
  let assign0 : Fin (List.finRange 6).length → Fin 2 :=
    fun i => ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
  have hcover : ∀ e ∈ (Finset.univ : Finset (Fin 6)), ∃ i : Fin 2,
      e ∈ machineSublist (List.finRange 6) assign0 i := fun e _ =>
    machineSublist_cover (List.finRange 6) assign0 (by rw [hord.2.1]; exact Finset.mem_univ e)
  have h2 := twoRoundHalfAlg_approx denseCapObj_isSubmodular denseCapObj_monotone
    denseCapObj_empty.ge (V := Finset.univ) (k := 2) (sample := [0, 3]) hcover
  have ht := multiRoundAlg_approx denseCapObj_isSubmodular denseCapObj_monotone
    denseCapObj_empty.ge (V := Finset.univ) (k := 2) (t := 2) (by decide)
    (samples := fun _ => [0, 3]) (fun _ _ => hcover)
  have hmem := memory_use_two_round_with_guess (m := 2) denseCapObj_isSubmodular (k := 2) (1 / 2)
    hord.1
  have htot := memory_use_two_round_total (m := 2) denseCapObj_isSubmodular (k := 2) (1 / 2)
    hord.1 (by decide)
  have hmulti := memory_use_multi_round (m := 2) denseCapObj_isSubmodular (k := 2) (t := 2)
    (thresholds := fun _ => (1 / 2 : ℝ)) (fun _ _ => by norm_num) hord.1 (fun _ => assign0)
  have hdense : IsDenseInput denseCapObj (List.finRange 6).toFinset 2 := by
    rw [hord.2.1, isDenseInput_iff]
    have hall : largeElems denseCapObj Finset.univ 2 = Finset.univ := by
      ext e
      simp only [mem_largeElems, Finset.mem_univ, true_and, iff_true, denseCapObj_optVal]
      unfold denseCapObj
      norm_num
    rw [hall, Finset.card_univ, Fintype.card_fin, Real.sqrt_le_left (by norm_num)]
    norm_num
  have hd_apx := denseTwoRoundAlg_approx_prob (m := 2) denseCapObj_isSubmodular
    denseCapObj_monotone denseCapObj_empty (k := 2) le_rfl (ε := 1 / 4) (by norm_num)
    (by norm_num) hord.1 hdense
  have hd_mem := denseTwoRoundAlg_memory_prob (m := 2) denseCapObj_isSubmodular
    denseCapObj_monotone denseCapObj_empty.ge (k := 2) (by decide) (ε := 1 / 4) hord.1 hord.2.2
    (by decide)
  have hm : Real.sqrt (((List.finRange 6).length : ℝ) / (2 : ℝ)) ≤ (2 : ℝ) := by
    rw [List.length_finRange, Real.sqrt_le_left (by norm_num)]
    norm_num
  have hcomb := combinedTwoRoundAlg_approx_prob (m := 2) denseCapObj_isSubmodular
    denseCapObj_monotone denseCapObj_empty (k := 2) le_rfl (ε := 1 / 4) (by norm_num)
    (by norm_num) hord.1 hord.2.2 hm
  exact ⟨h2.1, h2.2, ht.1, ht.2, hmem, htot, hmulti, hd_apx, hd_mem, hcomb⟩

/-- Joint non-vacuity witness for all sparse-input and combined theorems
(`sparseTwoRoundSentCard_le`, `sparseTwoRoundAlg_approx_prob`, `sparseTwoRound_allLarge_prob`,
`combinedTwoRoundAlg_approx_prob`) on the concrete strictly submodular sparse function
`sparseSpikeObj` on `Fin 6` with `k = 2`, `m = 2`, `ε = 1 / 4`. -/
theorem witness_sparse_main_theorems :
    let order := List.finRange 6
    (sparseCentralInput 2 order (fun i => ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩)).length ≤
      4 * 2 * 2 ∧
    1 - (2 : ℝ) * Real.exp (-(9 * (2 : ℝ) / 5)) ≤
      ((partitionPMF order.length 2).toOuterMeasure
        {assign | let G := sparseTwoRoundAlg sparseSpikeObj 2 (1 / 4) order assign
                  G.card ≤ 2 ∧ (1 / 2 - 1 / 4) * optVal sparseSpikeObj order.toFinset 2 ≤
                    sparseSpikeObj G}).toReal ∧
    1 - (2 : ℝ) * Real.exp (-(9 * (2 : ℝ) / 5)) ≤
      ((partitionPMF order.length 2).toOuterMeasure
        {assign | ∀ e ∈ largeElems sparseSpikeObj order.toFinset 2,
          e ∈ sparseCentralInput 2 order assign}).toReal ∧
    1 - Real.exp (-(4 * (2 : ℝ) / 5)) ≤
      ((partitionAndSamplePMF order.length 2 2).toOuterMeasure
        {p | let G := combinedTwoRoundAlg sparseSpikeObj 2 (1 / 4) order p.1 p.2
             G.card ≤ 2 ∧ (1 / 2 - 1 / 4) * optVal sparseSpikeObj order.toFinset 2 ≤
               sparseSpikeObj G}).toReal := by
  have hord := sparse_order_props
  have hsparse : IsSparseInput sparseSpikeObj (List.finRange 6).toFinset 2 := by
    rw [hord.2.1, isSparseInput_iff]
    have hle : largeElems sparseSpikeObj Finset.univ 2 ⊆ {0} := by
      intro e he
      rw [Finset.mem_singleton]
      by_contra hne
      have hge := (mem_largeElems.mp he).2
      rw [sparseSpikeObj_optVal] at hge
      unfold sparseSpikeObj at hge
      have hnot : (0 : Fin 6) ∉ ({e} : Finset (Fin 6)) := by simp [Ne.symm hne]
      rw [ite_eq_right hnot, zero_add, Finset.erase_eq_of_notMem hnot, Finset.card_singleton] at hge
      norm_num at hge
    have hcard_le : (largeElems sparseSpikeObj Finset.univ 2).card ≤ 1 :=
      (Finset.card_le_card hle).trans (by simp)
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : ((largeElems sparseSpikeObj Finset.univ 2).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
    have h2 : (1 : ℝ) ≤ Real.sqrt ((6 : ℝ) * (2 : ℝ)) := by
      rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
    exact h1.trans h2
  have hm : Real.sqrt (((List.finRange 6).length : ℝ) / (2 : ℝ)) ≤ (2 : ℝ) := by
    rw [List.length_finRange, Real.sqrt_le_left (by norm_num)]
    norm_num
  refine ⟨sparseTwoRoundSentCard_le (m := 2) 2 (List.finRange 6) _,
    sparseTwoRoundAlg_approx_prob (m := 2) sparseSpikeObj_isSubmodular sparseSpikeObj_monotone
      sparseSpikeObj_empty (k := 2) le_rfl (ε := 1 / 4) (by norm_num) (by norm_num)
      hord.1 hord.2.2 hsparse hm,
    sparseTwoRound_allLarge_prob (m := 2) hord.1 hord.2.2 hsparse hm,
    combinedTwoRoundAlg_approx_prob (m := 2) sparseSpikeObj_isSubmodular sparseSpikeObj_monotone
      sparseSpikeObj_empty (k := 2) le_rfl (ε := 1 / 4) (by norm_num) (by norm_num)
      hord.1 hord.2.2 hm⟩

/-- Joint non-vacuity witness for `threshold_optimality_finite` and `threshold_optimality`
at `t = 2`, `vstar = 1`, `α = ![2 / 3, 1 / 3]`, `ε = 1 / 10`. -/
theorem witness_threshold_optimality :
    let α : Fin 2 → ℝ := fun i => if i.1 = 0 then (2 / 3 : ℝ) else 1 / 3
    (∃ (k M : ℕ) (v : Fin M → ℝ) (order : List (Fin k ⊕ Fin M)),
      0 < k ∧ order.Nodup ∧ order.toFinset = Finset.univ ∧
      IsSubmodular (advObj k M 1 v) ∧ Monotone (advObj k M 1 v) ∧
      advObj k M 1 v ∅ = 0 ∧ 0 < optVal (advObj k M 1 v) Finset.univ k ∧
      advObj k M 1 v (thresholdGreedyRounds (advObj k M 1 v) k order (List.ofFn α)) <
        (1 - (1 - 1 / ((2 : ℝ) + 1)) ^ 2 + 1 / 10) *
          optVal (advObj k M 1 v) Finset.univ k) := by
  have hanti : Antitone (fun i : Fin 2 => if i.1 = 0 then (2 / 3 : ℝ) else 1 / 3) := by
    intro i j hij
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj]
    · norm_num
    · have := Fin.le_def.mp hij; omega
  exact threshold_optimality (t := 2) (by decide) (vstar := 1) zero_lt_one hanti (ε := 1 / 10)
    (by norm_num)

/-- Concrete non-vacuity witness for `chernoff_upper_tail` on two genuinely independent fair
Bernoulli(`1/2`) trials (`Fin 2 → Bool`). -/
theorem witness_chernoff_two_coins :
    let μ : Measure (Fin 2 → Bool) := (bernPiPMF 2 (1 / 2) (by norm_num)).toMeasure
    let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω => if ω i then 1 else 0
    μ.real {ω | (1 + (1 / 2 : ℝ)) * (1 : ℝ) ≤ ∑ i : Fin 2, X i ω} ≤
      Real.exp (-(1 / 2 : ℝ) ^ 2 * (1 : ℝ) / 3) := by
  classical
  intro μ X
  have hp : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  have h12 : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
  have h14 : (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
  have hval : ∀ ω : Fin 2 → Bool, bernPiPMF 2 (1 / 2) hp ω = (1 / 4 : ℝ≥0∞) := by
    intro ω
    rw [bernPiPMF_apply, Fin.prod_univ_two]
    have hc : ∀ b : Bool, coinPMF (1 / 2) hp b = (1 / 2 : ℝ≥0∞) := by
      intro b
      cases b
      · rw [coinPMF_false]
        have h1 : (1 : ℝ≥0∞) - ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
          rw [← ENNReal.coe_one, ← ENNReal.coe_sub]; norm_num
        exact h1
      · rw [coinPMF_true]; exact h12.symm
    rw [hc (ω 0), hc (ω 1), h12, ← ENNReal.coe_mul, h14]
    norm_num
  have hmeas_set : ∀ S : Set (Fin 2 → Bool),
      μ S = ((Finset.univ.filter fun ω : Fin 2 → Bool => ω ∈ S).card : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) := by
    intro S
    rw [PMF.toMeasure_apply_fintype]
    have hsum : ∑ ω : Fin 2 → Bool, S.indicator (bernPiPMF 2 (1 / 2) hp) ω =
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin 2 → Bool => ω ∈ S), (1 / 4 : ℝ≥0∞) := by
      simp only [Set.indicator_apply]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => hval ω
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hindep : iIndepFun X μ := iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s sets _ => by
    have hcases : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0, 1} := by
      by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · left; ext i; fin_cases i <;> simp [h0, h1]
    rcases hcases with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
      set S0 : Set (Fin 2 → Bool) := X 0 ⁻¹' sets 0
      set S1 : Set (Fin 2 → Bool) := X 1 ⁻¹' sets 1
      set S01 : Set (Fin 2 → Bool) := S0 ∩ S1
      have hinter : (⋂ i ∈ ({0, 1} : Finset (Fin 2)), X i ⁻¹' sets i) = S01 := by
        ext ω; simp [S01, S0, S1]
      rw [hinter, hmeas_set S01, hmeas_set S0, hmeas_set S1]
      let A0 : Finset Bool := Finset.univ.filter fun b => (if b then (1 : ℝ) else 0) ∈ sets 0
      let A1 : Finset Bool := Finset.univ.filter fun b => (if b then (1 : ℝ) else 0) ∈ sets 1
      have hc01 : (Finset.univ.filter fun ω : Fin 2 → Bool => ω ∈ S01).card =
          A0.card * A1.card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun ω _ => (ω 0, ω 1)) (fun ω hω => ?_) (fun a _ b _ hab => ?_)
          (fun q hq => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S01, S0, S1,
            Set.mem_inter_iff, Set.mem_preimage, X] at hω
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω.2⟩⟩
        · ext i; fin_cases i
          · exact (Prod.mk.inj hab).1
          · exact (Prod.mk.inj hab).2
        · refine ⟨fun i => if i = 0 then q.1 else q.2, ?_, by simp⟩
          simp only [Finset.mem_product, A0, A1, Finset.mem_filter, Finset.mem_univ,
            true_and] at hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S01, S0, S1,
            Set.mem_inter_iff, Set.mem_preimage, X, ↓reduceIte, Fin.one_eq_zero_iff,
            Nat.succ_ne_self]
          exact hq
      have hc0 : (Finset.univ.filter fun ω : Fin 2 → Bool => ω ∈ S0).card = A0.card * 2 := by
        have : (Finset.univ.filter fun ω : Fin 2 → Bool => ω ∈ S0).card =
            (A0 ×ˢ (Finset.univ : Finset Bool)).card :=
          Finset.card_bij (fun ω _ => (ω 0, ω 1))
            (fun ω hω => Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [S0, X] using hω⟩,
                Finset.mem_univ _⟩)
            (fun a _ b _ hab => by
              ext i; fin_cases i
              · exact (Prod.mk.inj hab).1
              · exact (Prod.mk.inj hab).2)
            (fun q hq => ⟨fun i => if i = 0 then q.1 else q.2, by
              simpa [S0, X, A0] using (Finset.mem_product.mp hq).1, by simp⟩)
        rw [this, Finset.card_product, Finset.card_univ, Fintype.card_bool]
      have hc1 : (Finset.univ.filter fun ω : Fin 2 → Bool => ω ∈ S1).card = 2 * A1.card := by
        have : (Finset.univ.filter fun ω : Fin 2 → Bool => ω ∈ S1).card =
            ((Finset.univ : Finset Bool) ×ˢ A1).card :=
          Finset.card_bij (fun ω _ => (ω 0, ω 1))
            (fun ω hω => Finset.mem_product.mpr
              ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [S1, X] using hω⟩⟩)
            (fun a _ b _ hab => by
              ext i; fin_cases i
              · exact (Prod.mk.inj hab).1
              · exact (Prod.mk.inj hab).2)
            (fun q hq => ⟨fun i => if i = 0 then q.1 else q.2, by
              simpa [S1, X, A1] using (Finset.mem_product.mp hq).2, by simp⟩)
        rw [this, Finset.card_product, Finset.card_univ, Fintype.card_bool]
      have h01' : ∀ (inst : DecidablePred fun ω : Fin 2 → Bool => ω ∈ S01),
          (@Finset.filter _ (fun ω => ω ∈ S01) inst Finset.univ).card = A0.card * A1.card :=
        fun _ => by convert hc01
      have h0' : ∀ (inst : DecidablePred fun ω : Fin 2 → Bool => ω ∈ S0),
          (@Finset.filter _ (fun ω => ω ∈ S0) inst Finset.univ).card = A0.card * 2 :=
        fun _ => by convert hc0
      have h1' : ∀ (inst : DecidablePred fun ω : Fin 2 → Bool => ω ∈ S1),
          (@Finset.filter _ (fun ω => ω ∈ S1) inst Finset.univ).card = 2 * A1.card :=
        fun _ => by convert hc1
      rw [h01', h0', h1']
      push_cast
      have h24 : (2 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
        rw [h14, h12, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul]; norm_num
      have h4 : ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) = (1 / 4 : ℝ≥0∞) := by
        rw [h12, ← ENNReal.coe_mul, h14]; norm_num
      calc ((A0.card : ℝ≥0∞) * (A1.card : ℝ≥0∞)) * (1 / 4 : ℝ≥0∞)
          = ((A0.card : ℝ≥0∞) * (A1.card : ℝ≥0∞)) * ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) := by rw [h4]
        _ = ((A0.card : ℝ≥0∞) * ((2 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞))) *
              ((A1.card : ℝ≥0∞) * ((2 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞))) := by rw [h24]; ring
        _ = ((A0.card : ℝ≥0∞) * 2 * (1 / 4 : ℝ≥0∞)) *
              ((2 : ℝ≥0∞) * (A1.card : ℝ≥0∞) * (1 / 4 : ℝ≥0∞)) := by ring
  have hint_sum : ∫ ω', ∑ i : Fin 2, X i ω' ∂μ = 1 := by
    rw [integral_fintype (Integrable.of_finite)]
    have hm_sing : ∀ ω : Fin 2 → Bool, μ.real {ω} = 1 / 4 := by
      intro ω
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete), hval ω]
      norm_num
    simp_rw [hm_sing, smul_eq_mul, Fin.sum_univ_two, X]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h0 : ∑ ω : Fin 2 → Bool, (if ω 0 = true then (1 : ℝ) else 0) = 2 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter fun ω : Fin 2 → Bool => ω 0 = true).card = 2 := by
        have hbij : (Finset.univ.filter fun ω : Fin 2 → Bool => ω 0 = true).card =
            (Finset.univ : Finset Bool).card :=
          Finset.card_bij (fun ω _ => ω 1) (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb hab => by
              have ha0 : a 0 = true := (Finset.mem_filter.mp ha).2
              have hb0 : b 0 = true := (Finset.mem_filter.mp hb).2
              ext i; fin_cases i
              · exact ha0.trans hb0.symm
              · exact hab)
            (fun b _ => ⟨fun i => if i = 0 then true else b, by simp, by simp⟩)
        rw [hbij, Finset.card_univ, Fintype.card_bool]
      rw [hcard]; norm_num
    have h1 : ∑ ω : Fin 2 → Bool, (if ω 1 = true then (1 : ℝ) else 0) = 2 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter fun ω : Fin 2 → Bool => ω 1 = true).card = 2 := by
        have hbij : (Finset.univ.filter fun ω : Fin 2 → Bool => ω 1 = true).card =
            (Finset.univ : Finset Bool).card :=
          Finset.card_bij (fun ω _ => ω 0) (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb hab => by
              have ha1 : a 1 = true := (Finset.mem_filter.mp ha).2
              have hb1 : b 1 = true := (Finset.mem_filter.mp hb).2
              ext i; fin_cases i
              · exact hab
              · exact ha1.trans hb1.symm)
            (fun b _ => ⟨fun i => if i = 0 then b else true, by simp, by simp⟩)
        rw [hbij, Finset.card_univ, Fintype.card_bool]
      rw [hcard]; norm_num
    rw [h0, h1]
    norm_num
  have hch := chernoff_upper_tail hindep (fun _ => Measurable.of_discrete)
    (fun i => Filter.Eventually.of_forall fun ω => by cases h : ω i <;> simp [X, h])
    (ε := 1 / 2) (by norm_num)
  rw [hint_sum] at hch
  have hrhs : -(min (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) * (1 : ℝ) / 3) =
      -(1 / 2 : ℝ) ^ 2 * (1 : ℝ) / 3 := by
    norm_num
  rw [hrhs] at hch
  exact hch

/-- Concrete non-vacuity witness for `azuma_submartingale_lower_tail` using a non-constant
one-step symmetric Rademacher martingale on `Bool` (`X 0 = 0`, `X (n+1) b = ±1`). -/
theorem witness_azuma_submartingale :
    let μ : Measure Bool := (coinPMF (1 / 2) (by norm_num)).toMeasure
    let X : ℕ → Bool → ℝ := fun n b => if n = 0 then 0 else if b then 1 else -1
    μ.real {ω | X 1 ω - X 0 ω ≤ -(1 : ℝ)} ≤ Real.exp (-(1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) := by
  intro μ X
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n => if n = 0 then ⊥ else ⊤
      mono' := fun i j hij => by
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun n => by
        split_ifs
        · exact bot_le
        · exact le_top }
  have hint_pos : ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂μ = 0 := by
    rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool]
    have hmt : μ.real {true} = 1 / 2 := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete),
        coinPMF_true]
      norm_num
    have hmf : μ.real {false} = 1 / 2 := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete),
        coinPMF_false]
      have h1 : (1 : ℝ≥0∞) - ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
        rw [← ENNReal.coe_one, ← ENNReal.coe_sub]; norm_num
      rw [h1]; norm_num
    simp [hmt, hmf]
  have hsub : Submartingale X ℱ μ := by
    refine submartingale_of_setIntegral_le ?_ (fun _ => Integrable.of_finite) ?_
    · intro n
      by_cases hn : n = 0
      · subst hn
        have : X 0 = fun _ => 0 := rfl
        rw [this]
        exact stronglyMeasurable_const
      · have htop : ℱ n = ⊤ := by simp [ℱ, hn]
        rw [htop]
        exact StronglyMeasurable.of_discrete
    · intro i j hij s hs
      by_cases hi : i = 0
      · subst hi
        have hbot : ℱ 0 = ⊥ := rfl
        rw [hbot] at hs
        rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
        · simp
        · simp only [Measure.restrict_univ]
          have hX0 : ∫ b, X 0 b ∂μ = 0 := by simp [X]
          rw [hX0]
          by_cases hj : j = 0
          · subst hj; simp [X]
          · have hXj : X j = fun b => if b then (1 : ℝ) else -1 := by
              funext b; simp [X, hj]
            rw [hXj, hint_pos]
      · have hj : j ≠ 0 := by omega
        have hEq : X i = X j := by funext b; simp [X, hi, hj]
        rw [hEq]
  have hbound : ∀ i < 1, ∀ᵐ ω ∂μ, |X i ω - X (i + 1) ω| ≤ (fun _ => (1 : ℝ)) i := by
    intro i hi
    refine Filter.Eventually.of_forall fun ω => ?_
    have hi0 : i = 0 := by omega
    subst hi0
    cases ω <;> simp [X]
  have haz := azuma_submartingale_lower_tail hsub 1 hbound (t := 1) zero_le_one
  rw [Finset.sum_range_one] at haz
  exact haz

end Papers.arxiv_1810_01489
