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
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1810_01489.Algorithms
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Sampling and Memory Analysis (Sections 2.1 and 2.2)

This module models Algorithm 3 (`alg:partition-and-sample`, `main.tex:152-167`) using finite
product probability mass functions (`Cslib.Probability.PMF.pi`) and proves the central-machine
memory bounds of Sections 2.1 and 2.2 of Liu and Vondrak,
*Submodular Optimization in the MapReduce Model* (`arXiv:1810.01489`):

1. **Lemma `lem:memory-use-2-round-with-guess`** (`main.tex:211-223`): with probability at least
   `1 - exp (-(2 - log 2) k)` (hence at least `1 - exp (-k)`), the number of filtered elements
   `⋃_i R_i` sent to the central machine `C` in Algorithm 4 is at most `√(nk)`. We also prove
   a Chernoff bound on `|S| + |⋃_i R_i| ≤ 6 √(nk)` via
   `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`.
2. **Multi-round memory bound** (`main.tex:266`): in Algorithm 5 (`alg:t-rounds`), across `t`
   independent stages, every stage sends at most `√(nk)` filtered elements to `C` with
   probability at least `1 - t * exp (-(2 - log 2) k)`.

The proof uses an exact multiplicative martingale over the independent Bernoulli(`p`) sampling
process of `PartitionAndSample`, avoiding any conditioning or block-rounding loss.

## Main definitions

* `Papers.arxiv_1810_01489.sampleProbNN`, `Papers.arxiv_1810_01489.sampleProb`:
  sampling probability `min 1 (4 √(k / n))`.
* `Papers.arxiv_1810_01489.coinPMF`, `Papers.arxiv_1810_01489.bernPiPMF`:
  independent Bernoulli(`p`) sampling distribution.
* `Papers.arxiv_1810_01489.samplePMF`, `Papers.arxiv_1810_01489.partitionPMF`,
  `Papers.arxiv_1810_01489.partitionAndSamplePMF`: Algorithm 3 (`alg:partition-and-sample`,
  `main.tex:152-167`).
* `Papers.arxiv_1810_01489.sampledSublist`, `Papers.arxiv_1810_01489.machineSublist`:
  sampled set `S` and machine partition `V_1, …, V_m`.

## Main results

* `Papers.arxiv_1810_01489.thresholdGreedy_filtered_tail_general`: exact exponential martingale
  tail bound for any deterministic initial set `G`, threshold `τ`, and ground-set ordering `L`.
* `Papers.arxiv_1810_01489.memory_use_two_round_with_guess`: Lemma
  `lem:memory-use-2-round-with-guess` (`main.tex:211-223`).
* `Papers.arxiv_1810_01489.memory_use_two_round_total`: total central-machine elements
  `|S| + |⋃_i R_i| ≤ 6 √(nk)` with probability `1 - exp (-(2 - log 2) k) - exp (-k / 12)`.
* `Papers.arxiv_1810_01489.memory_use_multi_round`: union bound over `t` rounds of Algorithm 5.

## References

* Paul Liu and Jan Vondrak, *Submodular Optimization in the MapReduce Model*, SOSA 2019 /
  `arXiv:1810.01489`, Sections 2.1 and 2.2.
-/

public section

namespace Papers.arxiv_1810_01489

open Cslib.Algorithms.Lean.Submodular Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ## Algorithm 3: `PartitionAndSample` (`alg:partition-and-sample`) -/

/-- Bernoulli(`p`) probability mass function on `Bool` (`true` with probability `p`,
`false` with probability `1 - p`). -/
noncomputable def coinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b => if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞), by
    have hsum : ∑ b : Bool, (if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      exact add_tsub_cancel_of_le (by exact_mod_cast hp)
    have h := hasSum_fintype (fun b : Bool => if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞))
    rwa [hsum] at h⟩

theorem coinPMF_true (p : ℝ≥0) (hp : p ≤ 1) : coinPMF p hp true = (p : ℝ≥0∞) := by rfl

theorem coinPMF_false (p : ℝ≥0) (hp : p ≤ 1) : coinPMF p hp false = 1 - (p : ℝ≥0∞) := by rfl

theorem coinPMF_true_toReal (p : ℝ≥0) (hp : p ≤ 1) : (coinPMF p hp true).toReal = (p : ℝ) := by
  simp [coinPMF_true]

theorem coinPMF_false_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (coinPMF p hp false).toReal = 1 - (p : ℝ) := by
  rw [coinPMF_false, ENNReal.toReal_sub_of_le (by exact_mod_cast hp) ENNReal.one_ne_top]
  simp

/-- Sampling probability `p = min(1, 4 √(k / n))` (`main.tex:163`) as a nonnegative real. -/
noncomputable def sampleProbNN (n k : ℕ) : ℝ≥0 :=
  min 1 (Real.toNNReal (4 * Real.sqrt ((k : ℝ) / (n : ℝ))))

theorem sampleProbNN_le_one (n k : ℕ) : sampleProbNN n k ≤ 1 :=
  min_le_left 1 _

theorem sampleProbNN_eq_one_of_one_le {n k : ℕ}
    (h : 1 ≤ 4 * Real.sqrt ((k : ℝ) / (n : ℝ))) : sampleProbNN n k = 1 := by
  apply min_eq_left
  rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
  exact h

/-- Sampling probability `p = min(1, 4 √(k / n))` as a real number. -/
noncomputable def sampleProb (n k : ℕ) : ℝ :=
  (sampleProbNN n k : ℝ)

theorem sampleProb_eq (n k : ℕ) :
    sampleProb n k = min 1 (4 * Real.sqrt ((k : ℝ) / (n : ℝ))) := by
  change ((min (1 : ℝ≥0) (Real.toNNReal (4 * Real.sqrt ((k : ℝ) / (n : ℝ)))) : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_min, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]

theorem sampleProbNN_coe (n k : ℕ) : (sampleProbNN n k : ℝ) = sampleProb n k := by rfl

theorem sampleProb_nonneg (n k : ℕ) : 0 ≤ sampleProb n k :=
  (sampleProbNN n k).2

theorem sampleProb_le_one (n k : ℕ) : sampleProb n k ≤ 1 :=
  sampleProbNN_le_one n k

/-- Product of `n` independent `Bernoulli(p)` trials, modeling independent sampling of each
element in `V` with probability `p`. -/
noncomputable def bernPiPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin n => coinPMF p hp)

theorem bernPiPMF_eq (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    bernPiPMF n p hp = Cslib.Probability.PMF.pi (fun _ : Fin n => coinPMF p hp) := by rfl

theorem bernPiPMF_apply (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (bits : Fin n → Bool) :
    bernPiPMF n p hp bits = ∏ i : Fin n, coinPMF p hp (bits i) := by
  unfold bernPiPMF
  exact pi_apply _ _

/-- Sampling distribution for `S` in Algorithm 3 (`alg:partition-and-sample`, `main.tex:163`). -/
noncomputable def samplePMF (n k : ℕ) : PMF (Fin n → Bool) :=
  bernPiPMF n (sampleProbNN n k) (sampleProbNN_le_one n k)

theorem samplePMF_eq (n k : ℕ) :
    samplePMF n k = bernPiPMF n (sampleProbNN n k) (sampleProbNN_le_one n k) := by rfl

/-- Uniform random partition distribution across `m` machines in Algorithm 3
(`main.tex:164`). -/
noncomputable def partitionPMF (n m : ℕ) [NeZero m] : PMF (Fin n → Fin m) :=
  Cslib.Probability.PMF.pi (fun _ : Fin n => uniformOfFintype (Fin m))

theorem partitionPMF_eq (n m : ℕ) [NeZero m] :
    partitionPMF n m = Cslib.Probability.PMF.pi (fun _ : Fin n => uniformOfFintype (Fin m)) := by
  rfl

theorem partitionPMF_apply (n m : ℕ) [NeZero m] (assign : Fin n → Fin m) :
    partitionPMF n m assign = ∏ i : Fin n, uniformOfFintype (Fin m) (assign i) := by
  unfold partitionPMF
  exact pi_apply _ _

/-- **Algorithm 3 (`PartitionAndSample`)** (`main.tex:152-167`, Algorithm
`alg:partition-and-sample`): independent random sample `S` with probability `p = min(1, 4√(k/n))`
and independent uniform random partition of `V` into `m` machines. -/
noncomputable def partitionAndSamplePMF (n k m : ℕ) [NeZero m] :
    PMF ((Fin n → Bool) × (Fin n → Fin m)) :=
  (samplePMF n k).bind fun bits => (partitionPMF n m).map fun assign => (bits, assign)

/-- Sublist of `order` selected by indicator vector `bits`, preserving the fixed iteration order. -/
def sampledSublist {α : Type*} (order : List α) (bits : Fin order.length → Bool) : List α :=
  ((List.finRange order.length).filter (fun i => bits i)).map (fun i => order[i])

theorem sampledSublist_eq {α : Type*} (order : List α) (bits : Fin order.length → Bool) :
    sampledSublist order bits =
      ((List.finRange order.length).filter (fun i => bits i)).map (fun i => order[i]) := by rfl

/-- Sublist of `order` assigned to machine `i` under partition `assign`. -/
def machineSublist {α : Type*} {m : ℕ} (order : List α)
    (assign : Fin order.length → Fin m) (i : Fin m) : List α :=
  ((List.finRange order.length).filter (fun j => decide (assign j = i))).map (fun j => order[j])

theorem machineSublist_eq {α : Type*} {m : ℕ} (order : List α)
    (assign : Fin order.length → Fin m) (i : Fin m) :
    machineSublist order assign i =
      ((List.finRange order.length).filter (fun j => decide (assign j = i))).map
        (fun j => order[j]) := by rfl

theorem sampledSublist_length {α : Type*} (order : List α) (bits : Fin order.length → Bool) :
    (sampledSublist order bits).length =
      (Finset.univ.filter (fun i : Fin order.length => bits i = true)).card := by
  unfold sampledSublist
  rw [List.length_map]
  have hnodup : (List.finRange order.length).Nodup := List.nodup_finRange order.length
  have hf_nodup : ((List.finRange order.length).filter (fun i => bits i)).Nodup :=
    hnodup.sublist List.filter_sublist
  rw [← List.toFinset_card_of_nodup hf_nodup]
  congr 1
  ext i
  simp

theorem sampledSublist_mem_ground {α : Type*} {order : List α} {bits : Fin order.length → Bool}
    {e : α} (he : e ∈ sampledSublist order bits) : e ∈ order := by
  unfold sampledSublist at he
  rw [List.mem_map] at he
  obtain ⟨i, _, rfl⟩ := he
  exact List.getElem_mem i.2

theorem machineSublist_cover {α : Type*} [DecidableEq α] {m : ℕ} (order : List α)
    (assign : Fin order.length → Fin m) {e : α} (he : e ∈ order.toFinset) :
    ∃ i : Fin m, e ∈ machineSublist order assign i := by
  have he' : e ∈ order := List.mem_toFinset.mp he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he'
  refine ⟨assign ⟨j, hj⟩, ?_⟩
  unfold machineSublist
  rw [List.mem_map]
  exact ⟨⟨j, hj⟩, List.mem_filter.mpr ⟨List.mem_finRange _, by simp⟩, rfl⟩

theorem machineSublist_mem_ground {α : Type*} {m : ℕ} {order : List α}
    {assign : Fin order.length → Fin m} {i : Fin m} {e : α}
    (he : e ∈ machineSublist order assign i) : e ∈ order := by
  unfold machineSublist at he
  rw [List.mem_map] at he
  obtain ⟨j, _, rfl⟩ := he
  exact List.getElem_mem j.2

/-- Total number of filtered elements sent across all `m` machines to `C` in one threshold stage
equals `0` when `|G₀| = k` and equals `|{j | f_{G₀}(order[j]) ≥ τ}|` when `|G₀| < k`
(independent of the partition `assign`). -/
theorem roundStageCentralInput_length_eq {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α)
    (order : List α) (sample : List α) (assign : Fin order.length → Fin m) :
    (roundStageCentralInput f k τ G sample (machineSublist order assign)).length =
      let G₀ := thresholdGreedy f k sample G τ
      if G₀.card < k then
        (Finset.univ.filter (fun j : Fin order.length =>
          @decide (τ ≤ marginalGain f G₀ order[j]) (Classical.dec _))).card
      else 0 := by
  set G₀ := thresholdGreedy f k sample G τ
  rw [roundStageCentralInput_eq, List.length_flatMap]
  by_cases hcard : G₀.card < k
  · simp only [hcard, ↓reduceIte]
    have hmsg : ∀ i : Fin m,
        (roundStageMachineMsg f k τ G sample (machineSublist order assign i)).length =
          (Finset.univ.filter (fun j : Fin order.length =>
            assign j = i ∧ τ ≤ marginalGain f G₀ order[j])).card := by
      intro i
      rw [roundStageMachineMsg_eq, ite_eq_left hcard, thresholdFilter_eq]
      unfold machineSublist
      rw [List.filter_map, List.length_map, List.filter_filter]
      dsimp only [Function.comp_def]
      change ((List.finRange order.length).filter (fun j =>
        (@decide (τ ≤ marginalGain f G₀ order[j]) (Classical.dec _)) &&
        decide (assign j = i))).length = _
      have hnodup : ((List.finRange order.length).filter (fun j =>
          (@decide (τ ≤ marginalGain f G₀ order[j]) (Classical.dec _)) &&
          decide (assign j = i))).Nodup :=
        (List.nodup_finRange order.length).sublist List.filter_sublist
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1
      ext j
      simp [and_comm]
    have hsum_list : ((List.finRange m).map (fun i =>
        (roundStageMachineMsg f k τ G sample (machineSublist order assign i)).length)).sum =
        ∑ i : Fin m, (Finset.univ.filter (fun j : Fin order.length =>
          assign j = i ∧ τ ≤ marginalGain f G₀ order[j])).card := by
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun i _ => hmsg i
    rw [hsum_list]
    have hbi : (Finset.univ.filter (fun j : Fin order.length =>
        @decide (τ ≤ marginalGain f G₀ order[j]) (Classical.dec _))) =
        Finset.univ.biUnion (fun i : Fin m =>
          Finset.univ.filter (fun j : Fin order.length =>
            assign j = i ∧ τ ≤ marginalGain f G₀ order[j])) := by
      ext j
      simp
    rw [hbi, Finset.card_biUnion]
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hne (hj₁.1.symm.trans hj₂.1)
  · simp only [hcard, ↓reduceIte]
    have hzero : ∀ i ∈ List.finRange m,
        (roundStageMachineMsg f k τ G sample (machineSublist order assign i)).length = 0 := by
      intro i _
      rw [roundStageMachineMsg_eq, ite_eq_right hcard]
      rfl
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hzero i hi

/-! ## Exact exponential martingale for `ThresholdGreedy` on Bernoulli samples -/

private noncomputable def scanGreedy {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) :
    Finset α → (L : List α) → (Fin L.length → Bool) → Finset α
  | G, [], _ => G
  | G, e :: rest, bits =>
    let G' := if bits 0 then thresholdGreedyStep f k τ G e else G
    scanGreedy f k τ G' rest (fun i => bits i.succ)

private theorem scanGreedy_eq_thresholdGreedy {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α) (L : List α)
    (bits : Fin L.length → Bool) :
    scanGreedy f k τ G L bits = thresholdGreedy f k (sampledSublist L bits) G τ := by
  induction L generalizing G with
  | nil =>
    simp [scanGreedy, sampledSublist]
  | cons e rest ih =>
    have hsublist : sampledSublist (e :: rest) bits =
        if bits 0 then e :: sampledSublist rest (fun i => bits i.succ)
        else sampledSublist rest (fun i => bits i.succ) := by
      unfold sampledSublist
      change ((List.finRange (rest.length + 1)).filter (fun i => bits i)).map
          (fun i => (e :: rest)[i]) = _
      rw [List.finRange_succ, List.filter_cons]
      cases hb : bits 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_map, List.map_map]
        rfl
      · simp only [↓reduceIte, List.map_cons]
        congr 1
        rw [List.filter_map, List.map_map]
        rfl
    rw [hsublist]
    conv_lhs => unfold scanGreedy
    cases hb : bits 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih G (fun i => bits i.succ)
    · simp only [↓reduceIte, thresholdGreedy_cons]
      exact ih (thresholdGreedyStep f k τ G e) (fun i => bits i.succ)

private noncomputable def eligCount {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) :
    Finset α → (L : List α) → (Fin L.length → Bool) → ℕ
  | _, [], _ => 0
  | G, e :: rest, bits =>
    let cond := τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G
    let G' := if bits 0 then thresholdGreedyStep f k τ G e else G
    (@ite _ cond (Classical.dec _) 1 0) + eligCount f k τ G' rest (fun i => bits i.succ)

private noncomputable def pickCount {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) :
    Finset α → (L : List α) → (Fin L.length → Bool) → ℕ
  | _, [], _ => 0
  | G, e :: rest, bits =>
    let cond := τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G
    let G' := if bits 0 then thresholdGreedyStep f k τ G e else G
    (@ite _ (cond ∧ bits 0 = true) (Classical.dec _) 1 0) +
      pickCount f k τ G' rest (fun i => bits i.succ)

private noncomputable def martWeight {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ p : ℝ) :
    Finset α → (L : List α) → (Fin L.length → Bool) → ℝ
  | _, [], _ => 1
  | G, e :: rest, bits =>
    let cond := τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G
    let G' := if bits 0 then thresholdGreedyStep f k τ G e else G
    let factor := @ite _ cond (Classical.dec _)
      ((if bits 0 then (1 / 2 : ℝ) else 1) / (1 - p / 2)) 1
    factor * martWeight f k τ p G' rest (fun i => bits i.succ)

private theorem martWeight_nonneg {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) {p : ℝ} (hp : p ≤ 1)
    (G : Finset α) (L : List α) (bits : Fin L.length → Bool) :
    0 ≤ martWeight f k τ p G L bits := by
  induction L generalizing G with
  | nil => exact zero_le_one
  | cons e rest ih =>
    unfold martWeight
    have hden : 0 < 1 - p / 2 := by linarith
    refine mul_nonneg ?_ (ih _ _)
    split_ifs <;> positivity

private theorem martWeight_eq_pow {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) {p : ℝ} (hp : p ≤ 1)
    (G : Finset α) (L : List α) (bits : Fin L.length → Bool) :
    martWeight f k τ p G L bits =
      (1 / 2 : ℝ) ^ (pickCount f k τ G L bits) /
        (1 - p / 2) ^ (eligCount f k τ G L bits) := by
  have hden : (1 - p / 2) ≠ 0 := by linarith
  induction L generalizing G with
  | nil => simp [martWeight, pickCount, eligCount]
  | cons e rest ih =>
    unfold martWeight pickCount eligCount
    dsimp only
    rw [ih _ (fun i => bits i.succ)]
    by_cases hc : τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G
    · rw [ite_eq_left hc, ite_eq_left hc]
      cases hb : bits 0
      · have hcf : ¬((τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) ∧ false = true) := by simp
        rw [ite_eq_right hcf]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add, pow_add, pow_one]
        field_simp [hden]
      · have hct : (τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) ∧ true = true := ⟨hc, rfl⟩
        rw [ite_eq_left hct]
        simp only [↓reduceIte, pow_add, pow_one]
        field_simp [hden]
    · have hcf : ¬((τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) ∧ bits 0 = true) :=
        fun h => hc h.1
      rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hcf]
      simp only [zero_add, one_mul]

private theorem scanGreedy_card_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α) (L : List α)
    (bits : Fin L.length → Bool) :
    (scanGreedy f k τ G L bits).card = G.card + pickCount f k τ G L bits := by
  induction L generalizing G with
  | nil => simp [scanGreedy, pickCount]
  | cons e rest ih =>
    unfold scanGreedy pickCount
    dsimp only
    rw [ih]
    cases hb : bits 0
    · have hcf : ¬((τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) ∧ false = true) := by simp
      rw [ite_eq_right hcf]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    · by_cases hcond : τ ≤ marginalGain f G e ∧ G.card < k
      · by_cases heG : e ∈ G
        · have hneg : ¬((τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) ∧ true = true) :=
            fun h => h.1.2.2 heG
          rw [ite_eq_right hneg]
          simp only [↓reduceIte, thresholdGreedyStep_of_pos hcond, Finset.insert_eq_of_mem heG,
            zero_add]
        · have hpos : (τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) ∧ true = true :=
            ⟨⟨hcond.1, hcond.2, heG⟩, rfl⟩
          rw [ite_eq_left hpos]
          simp only [↓reduceIte, thresholdGreedyStep_of_pos hcond, Finset.card_insert_of_notMem heG]
          omega
      · have hneg : ¬((τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) ∧ true = true) :=
          fun h => hcond ⟨h.1.1, h.1.2.1⟩
        rw [ite_eq_right hneg]
        simp only [↓reduceIte, thresholdGreedyStep_of_neg hcond, zero_add]

private theorem card_filter_le_eligCount {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (k : ℕ) (τ : ℝ)
    (G : Finset α) {L : List α} (hL : L.Nodup) (bits : Fin L.length → Bool)
    (hcard : (scanGreedy f k τ G L bits).card < k) :
    (Finset.univ.filter (fun j : Fin L.length =>
      L[j] ∉ G ∧ τ ≤ marginalGain f (scanGreedy f k τ G L bits) L[j])).card ≤
      eligCount f k τ G L bits := by
  induction L generalizing G with
  | nil => simp [eligCount]
  | cons e rest ih =>
    obtain ⟨he_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hL
    set G₁ := if bits 0 then thresholdGreedyStep f k τ G e else G
    set Gf := scanGreedy f k τ G₁ rest (fun i => bits i.succ)
    have hGf_eq : scanGreedy f k τ G (e :: rest) bits = Gf := rfl
    rw [hGf_eq] at hcard ⊢
    have hG_sub_G₁ : G ⊆ G₁ := by
      dsimp only [G₁]
      split_ifs
      · exact subset_thresholdGreedyStep f k τ G e
      · exact Finset.Subset.refl G
    have hG₁_sub_Gf : G₁ ⊆ Gf := by
      rw [show Gf = thresholdGreedy f k (sampledSublist rest (fun i => bits i.succ)) G₁ τ from
        scanGreedy_eq_thresholdGreedy f k τ G₁ rest (fun i => bits i.succ)]
      exact subset_thresholdGreedy f k _ G₁ τ
    have hG_sub_Gf : G ⊆ Gf := hG_sub_G₁.trans hG₁_sub_Gf
    have hG_card : G.card < k := (Finset.card_le_card hG_sub_Gf).trans_lt hcard
    have hrec := ih G₁ hrest_nodup (fun i => bits i.succ) hcard
    let S := Finset.univ.filter (fun j : Fin (e :: rest).length =>
      (e :: rest)[j] ∉ G ∧ τ ≤ marginalGain f Gf (e :: rest)[j])
    let S_tail := Finset.univ.filter (fun j : Fin rest.length =>
      rest[j] ∉ G₁ ∧ τ ≤ marginalGain f Gf rest[j])
    have hcard_split : S.card ≤ (if (0 : Fin (e :: rest).length) ∈ S then 1 else 0) +
        (Finset.univ.filter (fun j : Fin rest.length => j.succ ∈ S)).card := by
      let S₀ : Finset (Fin (e :: rest).length) :=
        if (0 : Fin (e :: rest).length) ∈ S then {0} else ∅
      let S₁ : Finset (Fin (e :: rest).length) :=
        (Finset.univ.filter (fun j : Fin rest.length => j.succ ∈ S)).image Fin.succ
      have hbi : S ⊆ S₀ ∪ S₁ := by
        intro j hj
        refine Fin.cases ?_ (fun i => ?_) j hj
        · intro h0
          exact Finset.mem_union_left _ (by simp [S₀, h0])
        · intro hi
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simpa using hi))
      calc S.card ≤ (S₀ ∪ S₁).card := Finset.card_le_card hbi
        _ ≤ S₀.card + S₁.card := Finset.card_union_le S₀ S₁
        _ = (if (0 : Fin (e :: rest).length) ∈ S then 1 else 0) +
            (Finset.univ.filter (fun j : Fin rest.length => j.succ ∈ S)).card := by
              congr 1
              · dsimp only [S₀]; split_ifs <;> simp
              · exact Finset.card_image_of_injective _ (Fin.succ_injective _)
    have htail_sub : Finset.univ.filter (fun j : Fin rest.length => j.succ ∈ S) ⊆ S_tail := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hj.2⟩
      intro hmem
      have hG1_sub : G₁ ⊆ insert e G := by
        dsimp only [G₁]
        split_ifs
        · by_cases hc : τ ≤ marginalGain f G e ∧ G.card < k
          · rw [thresholdGreedyStep_of_pos hc]
          · rw [thresholdGreedyStep_of_neg hc]
            exact Finset.subset_insert e G
        · exact Finset.subset_insert e G
      rcases Finset.mem_insert.mp (hG1_sub hmem) with heq | hmemG
      · exact he_not_rest (heq ▸ List.getElem_mem j.2)
      · exact hj.1 hmemG
    have h0_le : (if (0 : Fin (e :: rest).length) ∈ S then 1 else 0) ≤
        @ite _ (τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) (Classical.dec _) 1 0 := by
      by_cases h0 : (0 : Fin (e :: rest).length) ∈ S
      · rw [ite_eq_left h0]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h0
        have helig : τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G := by
          refine ⟨?_, hG_card, h0.1⟩
          by_cases heGf : e ∈ Gf
          · have heG1 : e ∈ G₁ := by
              have hsub_u : Gf ⊆ G₁ ∪ (sampledSublist rest (fun i => bits i.succ)).toFinset := by
                rw [show Gf = thresholdGreedy f k (sampledSublist rest (fun i => bits i.succ)) G₁ τ
                  from scanGreedy_eq_thresholdGreedy f k τ G₁ rest (fun i => bits i.succ)]
                exact thresholdGreedy_subset_union f k _ G₁ τ
              rcases Finset.mem_union.mp (hsub_u heGf) with h1 | h2
              · exact h1
              · exact absurd (sampledSublist_mem_ground (List.mem_toFinset.mp h2)) he_not_rest
            dsimp only [G₁] at heG1
            cases hb : bits 0
            · simp only [hb, Bool.false_eq_true, ↓reduceIte] at heG1
              exact absurd heG1 h0.1
            · simp only [hb, ↓reduceIte] at heG1
              by_contra hlt
              have hneg : ¬(τ ≤ marginalGain f G e ∧ G.card < k) := fun h => hlt h.1
              rw [thresholdGreedyStep_of_neg hneg] at heG1
              exact h0.1 heG1
          · exact h0.2.trans (hf.marginalGain_le e hG_sub_Gf heGf)
        rw [ite_eq_left helig]
      · rw [ite_eq_right h0]
        exact Nat.zero_le _
    conv_rhs => unfold eligCount
    dsimp only
    calc S.card
        ≤ (if (0 : Fin (e :: rest).length) ∈ S then 1 else 0) +
          (Finset.univ.filter (fun j : Fin rest.length => j.succ ∈ S)).card := hcard_split
      _ ≤ (@ite _ (τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) (Classical.dec _) 1 0) +
          S_tail.card := Nat.add_le_add h0_le (Finset.card_le_card htail_sub)
      _ ≤ (@ite _ (τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) (Classical.dec _) 1 0) +
          eligCount f k τ G₁ rest (fun i => bits i.succ) := Nat.add_le_add_left hrec _

private theorem martWeight_expect_eq_one {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (p : ℝ≥0) (hp : p ≤ 1)
    (G : Finset α) (L : List α) :
    ∑ bits : Fin L.length → Bool,
      (bernPiPMF L.length p hp bits).toReal * martWeight f k τ (p : ℝ) G L bits = 1 := by
  induction L generalizing G with
  | nil =>
    simp [martWeight, bernPiPMF]
  | cons e rest ih =>
    have hden : (1 - (p : ℝ) / 2) ≠ 0 := by
      have hp1 : (p : ℝ) ≤ 1 := hp
      linarith
    have hsplit : ∑ bits : Fin (rest.length + 1) → Bool,
        (bernPiPMF (rest.length + 1) p hp bits).toReal *
          martWeight f k τ (p : ℝ) G (e :: rest) bits =
        ∑ b : Bool, (coinPMF p hp b).toReal *
          ∑ restBits : Fin rest.length → Bool,
            (bernPiPMF rest.length p hp restBits).toReal *
              martWeight f k τ (p : ℝ) G (e :: rest) (Fin.cons b restBits) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (rest.length + 1) => Bool))]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun restBits _ => ?_
      change ((bernPiPMF (rest.length + 1) p hp (Fin.cons b restBits)).toReal *
        martWeight f k τ (p : ℝ) G (e :: rest) (Fin.cons b restBits)) = _
      have hpmf : bernPiPMF (rest.length + 1) p hp (Fin.cons b restBits) =
          coinPMF p hp b * bernPiPMF rest.length p hp restBits := by
        unfold bernPiPMF
        rw [pi_apply, pi_apply, Fin.prod_univ_succ]
        simp
      rw [hpmf, ENNReal.toReal_mul, mul_assoc]
    change ∑ bits : Fin (rest.length + 1) → Bool,
        (bernPiPMF (rest.length + 1) p hp bits).toReal *
          martWeight f k τ (p : ℝ) G (e :: rest) bits = 1
    rw [hsplit]
    have hcons : ∀ (b : Bool) (restBits : Fin rest.length → Bool),
        martWeight f k τ (p : ℝ) G (e :: rest) (Fin.cons b restBits) =
        (@ite _ (τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) (Classical.dec _)
          ((if b then (1 / 2 : ℝ) else 1) / (1 - (p : ℝ) / 2)) 1) *
          martWeight f k τ (p : ℝ)
            (if b then thresholdGreedyStep f k τ G e else G) rest restBits := by
      intro b restBits
      conv_lhs => unfold martWeight
      simp
    simp_rw [hcons, ← mul_assoc]
    have hpull : ∀ b : Bool,
        ∑ restBits : Fin rest.length → Bool,
          (bernPiPMF rest.length p hp restBits).toReal *
            (@ite _ (τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) (Classical.dec _)
              ((if b then (1 / 2 : ℝ) else 1) / (1 - (p : ℝ) / 2)) 1) *
            martWeight f k τ (p : ℝ)
              (if b then thresholdGreedyStep f k τ G e else G) rest restBits =
        (@ite _ (τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G) (Classical.dec _)
          ((if b then (1 / 2 : ℝ) else 1) / (1 - (p : ℝ) / 2)) 1) *
          ∑ restBits : Fin rest.length → Bool,
            (bernPiPMF rest.length p hp restBits).toReal *
              martWeight f k τ (p : ℝ)
                (if b then thresholdGreedyStep f k τ G e else G) rest restBits := by
      intro b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun restBits _ => by ring
    simp_rw [hpull]
    have hinner : ∀ b : Bool,
        ∑ restBits : Fin rest.length → Bool,
          (bernPiPMF rest.length p hp restBits).toReal *
            martWeight f k τ (p : ℝ)
              (if b then thresholdGreedyStep f k τ G e else G) rest restBits = 1 :=
      fun b => ih (if b then thresholdGreedyStep f k τ G e else G)
    simp_rw [hinner, mul_one, Fintype.sum_bool, coinPMF_true_toReal, coinPMF_false_toReal]
    by_cases hc : τ ≤ marginalGain f G e ∧ G.card < k ∧ e ∉ G
    · rw [ite_eq_left hc, ite_eq_left hc]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hden2 : (2 : ℝ) - (p : ℝ) ≠ 0 := by
        have hp1 : (p : ℝ) ≤ 1 := hp
        linarith
      field_simp [hden, hden2]
      ring
    · rw [ite_eq_right hc, ite_eq_right hc]
      ring

/-- **Core exponential martingale tail bound**: for any submodular `f`, deterministic starting
set `G` (`|G| ≤ k`), threshold `τ`, `Nodup` ground-set ordering `L`, and Bernoulli sampling
probability `p ≤ 1`, the probability that `ThresholdGreedy` on `S ~ Bernoulli(p)` ends with
`|G₀| < k` while at least `M` elements of `L \ G` still have marginal gain `≥ τ` is at most
`exp (k * log 2 - (p / 2) * M)`. -/
theorem thresholdGreedy_filtered_tail_general {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) {k : ℕ} {τ : ℝ}
    {G : Finset α} {L : List α} (hL : L.Nodup)
    (p : ℝ≥0) (hp : p ≤ 1) {M : ℝ} :
    ((bernPiPMF L.length p hp).toOuterMeasure
      {bits | let G₀ := thresholdGreedy f k (sampledSublist L bits) G τ
              G₀.card < k ∧
              M ≤ ((Finset.univ.filter (fun j : Fin L.length =>
                L[j] ∉ G ∧ τ ≤ marginalGain f G₀ L[j])).card : ℝ)}).toReal ≤
      Real.exp ((k : ℝ) * Real.log 2 - ((p : ℝ) / 2) * M) := by
  set E : Set (Fin L.length → Bool) :=
    {bits | let G₀ := thresholdGreedy f k (sampledSublist L bits) G τ
            G₀.card < k ∧
            M ≤ ((Finset.univ.filter (fun j : Fin L.length =>
              L[j] ∉ G ∧ τ ≤ marginalGain f G₀ L[j])).card : ℝ)}
  set thresh : ℝ := Real.exp (((p : ℝ) / 2) * M - (k : ℝ) * Real.log 2)
  have hthresh_pos : 0 < thresh := Real.exp_pos _
  have hbound_on_E : ∀ bits ∈ E, thresh ≤ martWeight f k τ (p : ℝ) G L bits := by
    intro bits hbits
    obtain ⟨hcard_lt, hM_le⟩ := hbits
    rw [← scanGreedy_eq_thresholdGreedy] at hcard_lt hM_le
    have hpick_le_k : pickCount f k τ G L bits ≤ k := by
      have hcard_eq := scanGreedy_card_eq f k τ G L bits
      omega
    have hM_le_elig : M ≤ (eligCount f k τ G L bits : ℝ) :=
      hM_le.trans (by exact_mod_cast card_filter_le_eligCount hf k τ G hL bits hcard_lt)
    rw [martWeight_eq_pow f k τ (show (p : ℝ) ≤ 1 from hp) G L bits]
    have hden_pos : 0 < 1 - (p : ℝ) / 2 := by
      have hp1 : (p : ℝ) ≤ 1 := hp
      linarith
    have hnum : Real.exp (-((k : ℝ) * Real.log 2)) ≤
        (1 / 2 : ℝ) ^ (pickCount f k τ G L bits) := by
      have h1 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (pickCount f k τ G L bits) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hpick_le_k
      have h2 : Real.exp (-((k : ℝ) * Real.log 2)) = (1 / 2 : ℝ) ^ k := by
        rw [← neg_mul, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
      exact h2 ▸ h1
    have hden_le : (1 - (p : ℝ) / 2) ^ (eligCount f k τ G L bits) ≤
        Real.exp (-(((p : ℝ) / 2) * M)) := by
      have hstep : 1 - (p : ℝ) / 2 ≤ Real.exp (-((p : ℝ) / 2)) := by
        linarith [Real.add_one_le_exp (-((p : ℝ) / 2))]
      calc (1 - (p : ℝ) / 2) ^ (eligCount f k τ G L bits)
          ≤ (Real.exp (-((p : ℝ) / 2))) ^ (eligCount f k τ G L bits) :=
            pow_le_pow_left₀ hden_pos.le hstep _
        _ = Real.exp (-(((p : ℝ) / 2) * (eligCount f k τ G L bits : ℝ))) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ Real.exp (-(((p : ℝ) / 2) * M)) := by
            refine Real.exp_le_exp.mpr ?_
            have hp0 : 0 ≤ (p : ℝ) / 2 := div_nonneg p.2 zero_le_two
            nlinarith
    have hden_pow_pos : 0 < (1 - (p : ℝ) / 2) ^ (eligCount f k τ G L bits) :=
      pow_pos hden_pos _
    rw [le_div_iff₀ hden_pow_pos]
    calc thresh * (1 - (p : ℝ) / 2) ^ (eligCount f k τ G L bits)
        ≤ thresh * Real.exp (-(((p : ℝ) / 2) * M)) :=
          mul_le_mul_of_nonneg_left hden_le hthresh_pos.le
      _ = Real.exp (-((k : ℝ) * Real.log 2)) := by
          dsimp only [thresh]
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ (1 / 2 : ℝ) ^ (pickCount f k τ G L bits) := hnum
  have hmarkov : thresh * ((bernPiPMF L.length p hp).toOuterMeasure E).toReal ≤ 1 := by
    rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
    have hle : ∑ bits : Fin L.length → Bool,
        thresh * (@ite _ (bits ∈ E) (Classical.propDecidable _)
          ((bernPiPMF L.length p hp bits).toReal) 0) ≤
        ∑ bits : Fin L.length → Bool,
          (bernPiPMF L.length p hp bits).toReal * martWeight f k τ (p : ℝ) G L bits := by
      refine Finset.sum_le_sum fun bits _ => ?_
      by_cases hbits : bits ∈ E
      · rw [ite_eq_left hbits, mul_comm]
        exact mul_le_mul_of_nonneg_left (hbound_on_E bits hbits) ENNReal.toReal_nonneg
      · rw [ite_eq_right hbits, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg
          (martWeight_nonneg f k τ (show (p : ℝ) ≤ 1 from hp) G L bits)
    exact hle.trans_eq (martWeight_expect_eq_one f k τ p hp G L)
  rw [← le_div_iff₀' hthresh_pos] at hmarkov
  refine hmarkov.trans_eq ?_
  dsimp only [thresh]
  rw [one_div, ← Real.exp_neg]
  congr 1
  ring

private theorem sampleProb_mul_sqrt_eq {n k : ℕ} (hn : 0 < n)
    (hlt : 4 * Real.sqrt ((k : ℝ) / (n : ℝ)) ≤ 1) :
    (sampleProb n k / 2) * Real.sqrt ((n : ℝ) * (k : ℝ)) = 2 * (k : ℝ) := by
  rw [sampleProb_eq, min_eq_right hlt]
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [Real.sqrt_div hk0, Real.sqrt_mul hn0.le]
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsk : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk0
  field_simp [hsn]
  nlinarith [hsk]

private theorem centralInput_le_sqrt_of_all_true {α : Type*} [DecidableEq α] {m : ℕ}
    {f : Finset α → ℝ} (hf : IsSubmodular f) {k : ℕ} {τ : ℝ}
    {G : Finset α} {order : List α} (horder : order.Nodup)
    (hG_or_τ : G = ∅ ∨ 0 < τ) (assign : Fin order.length → Fin m) :
    ((roundStageCentralInput f k τ G (sampledSublist order (fun _ => true))
      (machineSublist order assign)).length : ℝ) ≤
      Real.sqrt ((order.length : ℝ) * (k : ℝ)) := by
  rw [roundStageCentralInput_length_eq]
  have hS_eq : sampledSublist order (fun _ => true) = order := by
    unfold sampledSublist
    simp
  rw [hS_eq]
  dsimp only
  set G₀ := thresholdGreedy f k order G τ
  split_ifs with hcard
  · have hfilt_sub : ∀ j : Fin order.length,
        τ ≤ marginalGain f G₀ order[j] → order[j] ∈ G₀ := by
      intro j hj
      by_contra hnot
      have hlt : marginalGain f G₀ order[j] < τ :=
        marginalGain_lt_of_notMem_thresholdGreedy hf order G τ hcard
          (List.getElem_mem j.2) hnot
      linarith
    rcases hG_or_τ with rfl | hτ_pos
    · have hcard_le_k : (Finset.univ.filter (fun j : Fin order.length =>
          @decide (τ ≤ marginalGain f G₀ order[j]) (Classical.dec _))).card ≤ k := by
        have hle_G0 : (Finset.univ.filter (fun j : Fin order.length =>
            @decide (τ ≤ marginalGain f G₀ order[j]) (Classical.dec _))).card ≤ G₀.card := by
          have hinj : Function.Injective (fun j : Fin order.length => order[j]) := by
            intro i j hij
            exact Fin.ext ((List.Nodup.getElem_inj_iff horder).mp hij)
          rw [← Finset.card_image_of_injective _ hinj]
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj
          exact hfilt_sub j hj
        exact hle_G0.trans hcard.le
      have hcard_le_n : (Finset.univ.filter (fun j : Fin order.length =>
          @decide (τ ≤ marginalGain f G₀ order[j]) (Classical.dec _))).card ≤ order.length := by
        exact (Finset.card_filter_le _ _).trans (by simp)
      set c := (Finset.univ.filter (fun j : Fin order.length =>
          @decide (τ ≤ marginalGain f G₀ order[j]) (Classical.dec _))).card
      have hc_le_n : (c : ℝ) ≤ (order.length : ℝ) := by exact_mod_cast hcard_le_n
      have hc_le_k : (c : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard_le_k
      rw [Real.le_sqrt (Nat.cast_nonneg c) (by positivity)]
      nlinarith
    · have hempty : Finset.univ.filter (fun j : Fin order.length =>
          @decide (τ ≤ marginalGain f G₀ order[j]) (Classical.dec _)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        simp only [decide_eq_true_eq, not_le]
        by_cases hmem : order[j] ∈ G₀
        · rw [marginalGain_of_mem hmem]
          exact hτ_pos
        · exact marginalGain_lt_of_notMem_thresholdGreedy hf order G τ hcard
            (List.getElem_mem j.2) hmem
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact Real.sqrt_nonneg _
  · rw [Nat.cast_zero]
    exact Real.sqrt_nonneg _

/-- Single-stage memory tail bound for arbitrary deterministic starting set `G` (with `G = ∅`
or `0 < τ`): under `samplePMF order.length k`, the probability that the filtered elements sent
to the central machine exceed `√(nk)` is at most `exp (-(2 - log 2) * k)`. -/
theorem stage_memory_tail {α : Type*} [DecidableEq α] {m : ℕ}
    {f : Finset α → ℝ} (hf : IsSubmodular f) {k : ℕ} {τ : ℝ}
    {G : Finset α} {order : List α} (horder : order.Nodup)
    (hG_or_τ : G = ∅ ∨ 0 < τ) (assign : Fin order.length → Fin m) :
    ((samplePMF order.length k).toOuterMeasure
      {bits | Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
        ((roundStageCentralInput f k τ G (sampledSublist order bits)
          (machineSublist order assign)).length : ℝ)}).toReal ≤
      Real.exp (-((2 - Real.log 2) * (k : ℝ))) := by
  rcases Nat.eq_zero_or_pos order.length with hn0 | hn_pos
  · have hlen0 : order = [] := List.eq_nil_of_length_eq_zero hn0
    subst hlen0
    have hzero : {bits : Fin ([] : List α).length → Bool |
        Real.sqrt ((([] : List α).length : ℝ) * (k : ℝ)) <
          ((roundStageCentralInput f k τ G (sampledSublist [] bits)
            (machineSublist [] assign)).length : ℝ)} = ∅ := by
      ext bits
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [roundStageCentralInput_length_eq]
      simp
    rw [hzero]
    simp [(Real.exp_pos _).le]
  · rcases le_or_gt (4 * Real.sqrt ((k : ℝ) / (order.length : ℝ))) 1 with hp_le | hp_gt
    · have hsub : {bits : Fin order.length → Bool |
          Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
            ((roundStageCentralInput f k τ G (sampledSublist order bits)
              (machineSublist order assign)).length : ℝ)} ⊆
          {bits | let G₀ := thresholdGreedy f k (sampledSublist order bits) G τ
                  G₀.card < k ∧
                  Real.sqrt ((order.length : ℝ) * (k : ℝ)) ≤
                    ((Finset.univ.filter (fun j : Fin order.length =>
                      order[j] ∉ G ∧ τ ≤ marginalGain f G₀ order[j])).card : ℝ)} := by
        intro bits hbits
        simp only [Set.mem_ofPred_eq] at hbits ⊢
        rw [roundStageCentralInput_length_eq] at hbits
        dsimp only at hbits ⊢
        set G₀ := thresholdGreedy f k (sampledSublist order bits) G τ
        by_cases hcard : G₀.card < k
        · simp only [hcard, ↓reduceIte] at hbits
          refine ⟨hcard, hbits.le.trans ?_⟩
          exact_mod_cast Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
            refine ⟨?_, hj⟩
            rcases hG_or_τ with rfl | hτ_pos
            · exact Finset.notMem_empty _
            · intro hmemG
              have hmemG0 : order[j] ∈ G₀ := subset_thresholdGreedy f k _ G τ hmemG
              rw [marginalGain_of_mem hmemG0] at hj
              linarith
        · simp only [hcard, ↓reduceIte, Nat.cast_zero] at hbits
          exact absurd hbits (not_lt.mpr (Real.sqrt_nonneg _))
      have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((samplePMF order.length k).toOuterMeasure.mono hsub)
      refine hmono.trans ?_
      have htail := thresholdGreedy_filtered_tail_general (k := k) (τ := τ) hf (G := G) horder
        (sampleProbNN order.length k) (sampleProbNN_le_one order.length k)
        (M := Real.sqrt ((order.length : ℝ) * (k : ℝ)))
      refine htail.trans_eq (congrArg Real.exp ?_)
      have hmul := sampleProb_mul_sqrt_eq hn_pos hp_le
      change (k : ℝ) * Real.log 2 - (sampleProb order.length k / 2) *
        Real.sqrt ((order.length : ℝ) * (k : ℝ)) = -((2 - Real.log 2) * (k : ℝ))
      rw [hmul]
      ring
    · have hp1 : sampleProbNN order.length k = 1 := sampleProbNN_eq_one_of_one_le hp_gt.le
      have hzero : ((samplePMF order.length k).toOuterMeasure
          {bits | Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
            ((roundStageCentralInput f k τ G (sampledSublist order bits)
              (machineSublist order assign)).length : ℝ)}).toReal = 0 := by
        rw [toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun bits _ => ?_
        split_ifs with hbits
        · simp only [Set.mem_ofPred_eq] at hbits
          by_cases hall : bits = fun _ => true
          · subst hall
            exact absurd hbits (not_lt.mpr (centralInput_le_sqrt_of_all_true hf horder hG_or_τ
              assign))
          · have hex : ∃ i : Fin order.length, bits i = false := by
              by_contra h
              push Not at h
              apply hall
              ext i
              cases hbi : bits i
              · exact absurd hbi (h i)
              · rfl
            obtain ⟨i, hi⟩ := hex
            have hpmf0 : samplePMF order.length k bits = 0 := by
              unfold samplePMF bernPiPMF
              rw [pi_apply]
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              rw [hi, coinPMF_false, hp1]
              simp
            simp [hpmf0]
        · rfl
      rw [hzero]
      exact (Real.exp_pos _).le

theorem partitionAndSamplePMF_apply_toReal (n k m : ℕ) [NeZero m]
    (bits : Fin n → Bool) (assign : Fin n → Fin m) :
    (partitionAndSamplePMF n k m (bits, assign)).toReal =
      (samplePMF n k bits).toReal * (partitionPMF n m assign).toReal := by
  unfold partitionAndSamplePMF
  rw [PMF.bind_apply, tsum_eq_single bits]
  · rw [PMF.map_apply, tsum_eq_single assign]
    · simp [ENNReal.toReal_mul]
    · intro a' ha'
      simp [Prod.mk.injEq, ha'.symm]
  · intro b' hb'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun a' => by simp [Prod.mk.injEq, hb'.symm],
      mul_zero]

/-- **Lemma `lem:memory-use-2-round-with-guess`** (`main.tex:211-223`):
In Algorithm 4 (`alg:one-half-two-round-with-guess`) with `PartitionAndSample`, the number of
filtered elements `⋃_i R_i` sent from the worker machines to the central machine `C` has
cardinality at most `√(nk)` with probability at least `1 - exp (-(2 - log 2) * k)` (and in
particular at least `1 - exp (-k)`). -/
theorem memory_use_two_round_with_guess {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    {f : Finset α → ℝ} (hf : IsSubmodular f) {k : ℕ} (τ : ℝ)
    {order : List α} (horder : order.Nodup) :
    1 - Real.exp (-((2 - Real.log 2) * (k : ℝ))) ≤
      ((partitionAndSamplePMF order.length k m).toOuterMeasure
        {p | ((roundStageCentralInput f k τ ∅ (sampledSublist order p.1)
          (machineSublist order p.2)).length : ℝ) ≤
          Real.sqrt ((order.length : ℝ) * (k : ℝ))}).toReal := by
  set E : Set ((Fin order.length → Bool) × (Fin order.length → Fin m)) :=
    {p | ((roundStageCentralInput f k τ ∅ (sampledSublist order p.1)
      (machineSublist order p.2)).length : ℝ) ≤ Real.sqrt ((order.length : ℝ) * (k : ℝ))}
  have hcompl := toOuterMeasure_toReal_add_compl (partitionAndSamplePMF order.length k m) E
  suffices hbad : ((partitionAndSamplePMF order.length k m).toOuterMeasure Eᶜ).toReal ≤
      Real.exp (-((2 - Real.log 2) * (k : ℝ))) by linarith
  let a₀ : Fin order.length → Fin m := fun _ => 0
  have hlen_indep : ∀ (bits : Fin order.length → Bool) (assign : Fin order.length → Fin m),
      (roundStageCentralInput f k τ ∅ (sampledSublist order bits)
        (machineSublist order assign)).length =
      (roundStageCentralInput f k τ ∅ (sampledSublist order bits)
        (machineSublist order a₀)).length := by
    intro bits assign
    rw [roundStageCentralInput_length_eq, roundStageCentralInput_length_eq]
  have hmarg : ((partitionAndSamplePMF order.length k m).toOuterMeasure Eᶜ).toReal =
      ((samplePMF order.length k).toOuterMeasure
        {bits | Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
          ((roundStageCentralInput f k τ ∅ (sampledSublist order bits)
            (machineSublist order a₀)).length : ℝ)}).toReal := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun bits _ => ?_
    have hmem_iff : ∀ assign : Fin order.length → Fin m,
        ((bits, assign) ∈ Eᶜ) ↔
        Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
          ((roundStageCentralInput f k τ ∅ (sampledSublist order bits)
            (machineSublist order a₀)).length : ℝ) := by
      intro assign
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hlen_indep bits assign]
    by_cases hb : Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
        ((roundStageCentralInput f k τ ∅ (sampledSublist order bits)
          (machineSublist order a₀)).length : ℝ)
    · simp only [Set.mem_ofPred_eq, hb, ↓reduceIte, hmem_iff]
      simp_rw [partitionAndSamplePMF_apply_toReal, ← Finset.mul_sum,
        sum_toReal (partitionPMF order.length m), mul_one]
    · simp only [Set.mem_ofPred_eq, hb, ↓reduceIte, hmem_iff, Finset.sum_const_zero]
  rw [hmarg]
  exact stage_memory_tail hf horder (Or.inl rfl) a₀

/-- Simplified exponential constant: `1 - exp (-k) ≤ 1 - exp (-(2 - log 2) * k)`. -/
theorem one_sub_exp_neg_le_memory_prob (k : ℕ) :
    1 - Real.exp (-(k : ℝ)) ≤ 1 - Real.exp (-((2 - Real.log 2) * (k : ℝ))) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hexp : Real.exp (-((2 - Real.log 2) * (k : ℝ))) ≤ Real.exp (-(k : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-- Total elements received by the central machine `C` in Algorithm 4 (counting both the sample
`S` from `PartitionAndSample` and the filtered messages `⋃_i R_i`): when `k ≤ n`,
`|S| + |⋃_i R_i| ≤ 6 √(nk)` with probability at least `1 - exp (-(2 - log 2) k) - exp (-k / 12)`. -/
theorem memory_use_two_round_total {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    {f : Finset α → ℝ} (hf : IsSubmodular f) {k : ℕ} (τ : ℝ)
    {order : List α} (horder : order.Nodup) (hkn : k ≤ order.length) :
    1 - Real.exp (-((2 - Real.log 2) * (k : ℝ))) - Real.exp (-((k : ℝ) / 12)) ≤
      ((partitionAndSamplePMF order.length k m).toOuterMeasure
        {p | ((sampledSublist order p.1).length +
          (roundStageCentralInput f k τ ∅ (sampledSublist order p.1)
            (machineSublist order p.2)).length : ℝ) ≤
          6 * Real.sqrt ((order.length : ℝ) * (k : ℝ))}).toReal := by
  set n := order.length
  set μ_bound : ℝ := 4 * Real.sqrt ((n : ℝ) * (k : ℝ))
  have hS_tail : ((samplePMF n k).toOuterMeasure
      {bits | 5 * Real.sqrt ((n : ℝ) * (k : ℝ)) <
        ((sampledSublist order bits).length : ℝ)}).toReal ≤
      Real.exp (-((k : ℝ) / 12)) := by
    let score : Fin n → Bool → ℝ := fun _ b => if b then 1 else 0
    have hscore : ∀ i a, a ∈ (coinPMF (sampleProbNN n k) (sampleProbNN_le_one n k)).support →
        score i a ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ a _
      cases a <;> simp [score]
    have hmean_le : ∑ i : Fin n, ∑ a : Bool,
        (coinPMF (sampleProbNN n k) (sampleProbNN_le_one n k) a).toReal * score i a ≤
        μ_bound := by
      have hterm : ∀ i : Fin n, ∑ a : Bool,
          (coinPMF (sampleProbNN n k) (sampleProbNN_le_one n k) a).toReal * score i a =
          sampleProb n k := by
        intro i
        rw [Fintype.sum_bool, coinPMF_true_toReal]
        simp [score, sampleProb]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · simp [hn0, μ_bound]
      · have hle : sampleProb n k ≤ 4 * Real.sqrt ((k : ℝ) / (n : ℝ)) := by
          rw [sampleProb_eq]
          exact min_le_right _ _
        calc (n : ℝ) * sampleProb n k
            ≤ (n : ℝ) * (4 * Real.sqrt ((k : ℝ) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
          _ = 4 * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
              have hn0' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
              rw [Real.sqrt_div (Nat.cast_nonneg k), Real.sqrt_mul hn0'.le]
              have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0').ne'
              have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0'.le
              field_simp [hsn]
              rw [hsq]
              ring
    have hchernoff := pi_sum_ge_one_add_mul_of_le_one
      (fun _ : Fin n => coinPMF (sampleProbNN n k) (sampleProbNN_le_one n k))
      score hscore hmean_le (δ := 1 / 4) (by norm_num) (by norm_num)
    have hsub : {bits : Fin n → Bool | 5 * Real.sqrt ((n : ℝ) * (k : ℝ)) <
        ((sampledSublist order bits).length : ℝ)} ⊆
        {bits : Fin n → Bool | (1 + (1 / 4 : ℝ)) * μ_bound ≤ ∑ i : Fin n, score i (bits i)} := by
      intro bits hbits
      simp only [Set.mem_ofPred_eq] at hbits ⊢
      have hlen : (∑ i : Fin n, score i (bits i)) = ((sampledSublist order bits).length : ℝ) := by
        rw [sampledSublist_length]
        simp only [score, Finset.sum_boole]
        congr 1
      rw [hlen]
      dsimp only [μ_bound]
      linarith
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((samplePMF n k).toOuterMeasure.mono hsub)
    refine hmono.trans (hchernoff.trans (Real.exp_le_exp.mpr ?_))
    have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg k) (by positivity)]
      have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only [μ_bound]
    linarith
  set E_tot : Set ((Fin n → Bool) × (Fin n → Fin m)) :=
    {p | ((sampledSublist order p.1).length +
      (roundStageCentralInput f k τ ∅ (sampledSublist order p.1)
        (machineSublist order p.2)).length : ℝ) ≤ 6 * Real.sqrt ((n : ℝ) * (k : ℝ))}
  set E_R : Set ((Fin n → Bool) × (Fin n → Fin m)) :=
    {p | ((roundStageCentralInput f k τ ∅ (sampledSublist order p.1)
      (machineSublist order p.2)).length : ℝ) ≤ Real.sqrt ((n : ℝ) * (k : ℝ))}
  set E_S : Set ((Fin n → Bool) × (Fin n → Fin m)) :=
    {p | 5 * Real.sqrt ((n : ℝ) * (k : ℝ)) < ((sampledSublist order p.1).length : ℝ)}
  have hcompl_tot := toOuterMeasure_toReal_add_compl (partitionAndSamplePMF n k m) E_tot
  have hcompl_R := toOuterMeasure_toReal_add_compl (partitionAndSamplePMF n k m) E_R
  have hR_good : 1 - Real.exp (-((2 - Real.log 2) * (k : ℝ))) ≤
      ((partitionAndSamplePMF n k m).toOuterMeasure E_R).toReal :=
    memory_use_two_round_with_guess (m := m) hf τ horder
  have hR_bad : ((partitionAndSamplePMF n k m).toOuterMeasure E_Rᶜ).toReal ≤
      Real.exp (-((2 - Real.log 2) * (k : ℝ))) := by linarith
  have hS_pair : ((partitionAndSamplePMF n k m).toOuterMeasure E_S).toReal =
      ((samplePMF n k).toOuterMeasure
        {bits | 5 * Real.sqrt ((n : ℝ) * (k : ℝ)) <
          ((sampledSublist order bits).length : ℝ)}).toReal := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun bits _ => ?_
    by_cases hb : 5 * Real.sqrt ((n : ℝ) * (k : ℝ)) < ((sampledSublist order bits).length : ℝ)
    · simp only [E_S, Set.mem_ofPred_eq, hb, ↓reduceIte]
      simp_rw [partitionAndSamplePMF_apply_toReal, ← Finset.mul_sum,
        sum_toReal (partitionPMF n m), mul_one]
    · simp only [E_S, Set.mem_ofPred_eq, hb, ↓reduceIte, Finset.sum_const_zero]
  have hunion : E_totᶜ ⊆ E_S ∪ E_Rᶜ := by
    intro p hp
    simp only [E_tot, E_S, E_R, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_le] at hp ⊢
    by_contra h
    push Not at h
    linarith
  have hbad_le : ((partitionAndSamplePMF n k m).toOuterMeasure E_totᶜ).toReal ≤
      ((partitionAndSamplePMF n k m).toOuterMeasure E_S).toReal +
        ((partitionAndSamplePMF n k m).toOuterMeasure E_Rᶜ).toReal := by
    have h1 := (partitionAndSamplePMF n k m).toOuterMeasure.mono hunion
    have h2 := MeasureTheory.measure_union_le (μ := (partitionAndSamplePMF n k m).toOuterMeasure)
      E_S E_Rᶜ
    have h3 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) (h1.trans h2)
    rwa [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] at h3
  change 1 - Real.exp (-((2 - Real.log 2) * (k : ℝ))) - Real.exp (-((k : ℝ) / 12)) ≤
    ((partitionAndSamplePMF n k m).toOuterMeasure E_tot).toReal
  linarith

/-- Recursive helper for `r` stages starting from initial set `G₀` (used to avoid dependent
`Nat.rec` elaboration issues in `memory_use_multi_round`). -/
private noncomputable def stageLoop {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (order : List α) (thr : ℕ → ℝ)
    (asgn : ℕ → Fin order.length → Fin m) {r : ℕ}
    (bs : Fin r → Fin order.length → Bool) (G₀ : Finset α) : ℕ → Finset α
  | 0 => G₀
  | ℓ + 1 =>
    if hℓ : ℓ < r then
      roundStage f k (thr (ℓ + 1)) (stageLoop f k order thr asgn bs G₀ ℓ)
        (sampledSublist order (bs ⟨ℓ, hℓ⟩)) (machineSublist order (asgn ℓ))
    else stageLoop f k order thr asgn bs G₀ ℓ

/-- **Multi-round memory bound** (`main.tex:266`):
Across `t` independent `PartitionAndSample` stages in Algorithm 5 (`alg:t-rounds`) with positive
thresholds `α_1, …, α_t`, the probability that every stage sends at most `√(nk)` filtered elements
to the central machine `C` is at least `1 - t * exp (-(2 - log 2) * k)`. -/
theorem memory_use_multi_round {α : Type*} [DecidableEq α] {m : ℕ}
    {f : Finset α → ℝ} (hf : IsSubmodular f) {k t : ℕ}
    {thresholds : ℕ → ℝ} (hthr_pos : ∀ ℓ < t, 0 < thresholds (ℓ + 1))
    {order : List α} (horder : order.Nodup)
    (assigns : ℕ → Fin order.length → Fin m) :
    1 - (t : ℝ) * Real.exp (-((2 - Real.log 2) * (k : ℝ))) ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin t => samplePMF order.length k)).toOuterMeasure
        {bitsSeq | ∀ ℓ : Fin t,
          let samples : ℕ → List α := fun j =>
            if hj : j < t then sampledSublist order (bitsSeq ⟨j, hj⟩) else []
          let machines : ℕ → Fin m → List α := fun j => machineSublist order (assigns j)
          let G_prev := multiRoundAlgLoop f k thresholds samples machines ℓ.1
          ((roundStageCentralInput f k (thresholds (ℓ.1 + 1)) G_prev
            (sampledSublist order (bitsSeq ℓ)) (machines ℓ.1)).length : ℝ) ≤
            Real.sqrt ((order.length : ℝ) * (k : ℝ))}).toReal := by
  have hbad : ∀ (r : ℕ) (G₀ : Finset α) (thr : ℕ → ℝ) (asgn : ℕ → Fin order.length → Fin m),
      (∀ ℓ < r, 0 < thr (ℓ + 1)) →
      ((Cslib.Probability.PMF.pi (fun _ : Fin r => samplePMF order.length k)).toOuterMeasure
        {bs | ∃ ℓ : Fin r,
          Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
            ((roundStageCentralInput f k (thr (ℓ.1 + 1)) (stageLoop f k order thr asgn bs G₀ ℓ.1)
              (sampledSublist order (bs ℓ))
              (machineSublist order (asgn ℓ.1))).length : ℝ)}).toReal ≤
        (r : ℝ) * Real.exp (-((2 - Real.log 2) * (k : ℝ))) := by
    intro r
    induction r with
    | zero =>
      intro G₀ thr asgn _
      have hempty : {bs : Fin 0 → Fin order.length → Bool | ∃ ℓ : Fin 0,
          Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
            ((roundStageCentralInput f k (thr (ℓ.1 + 1)) (stageLoop f k order thr asgn bs G₀ ℓ.1)
              (sampledSublist order (bs ℓ))
              (machineSublist order (asgn ℓ.1))).length : ℝ)} = ∅ := by
        ext bs
        simp
      rw [hempty]
      simp
    | succ r ih =>
      intro G₀ thr asgn hpos
      let P := Cslib.Probability.PMF.pi (fun _ : Fin (r + 1) => samplePMF order.length k)
      let P' := Cslib.Probability.PMF.pi (fun _ : Fin r => samplePMF order.length k)
      let E₀ : Set (Fin (r + 1) → Fin order.length → Bool) :=
        {bs | Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
          ((roundStageCentralInput f k (thr 1) G₀ (sampledSublist order (bs 0))
            (machineSublist order (asgn 0))).length : ℝ)}
      let nextG : (Fin order.length → Bool) → Finset α := fun b₀ =>
        roundStage f k (thr 1) G₀ (sampledSublist order b₀) (machineSublist order (asgn 0))
      let E_rest : Set (Fin (r + 1) → Fin order.length → Bool) :=
        {bs | ∃ ℓ : Fin r,
          Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
            ((roundStageCentralInput f k (thr (ℓ.1 + 2))
              (stageLoop f k order (fun j => thr (j + 1)) (fun j => asgn (j + 1))
                (fun j => bs j.succ) (nextG (bs 0)) ℓ.1)
              (sampledSublist order (bs ℓ.succ))
              (machineSublist order (asgn (ℓ.1 + 1)))).length : ℝ)}
      have hloop_succ : ∀ (bs : Fin (r + 1) → Fin order.length → Bool) (j : ℕ),
          j ≤ r →
          stageLoop f k order thr asgn bs G₀ (j + 1) =
          stageLoop f k order (fun i => thr (i + 1)) (fun i => asgn (i + 1))
            (fun i => bs i.succ) (nextG (bs 0)) j := by
        intro bs j hj
        induction j with
        | zero =>
          unfold stageLoop
          rw [dite_eq_left (Nat.succ_pos r)]
          rfl
        | succ j ihj =>
          have hjr : j < r := Nat.lt_of_succ_le hj
          have hjr1 : j + 1 < r + 1 := Nat.succ_lt_succ hjr
          conv_lhs => unfold stageLoop
          conv_rhs => unfold stageLoop
          rw [dite_eq_left hjr1, dite_eq_left hjr, ihj hjr.le]
          rfl
      have hsub : {bs : Fin (r + 1) → Fin order.length → Bool | ∃ ℓ : Fin (r + 1),
          Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
            ((roundStageCentralInput f k (thr (ℓ.1 + 1)) (stageLoop f k order thr asgn bs G₀ ℓ.1)
              (sampledSublist order (bs ℓ))
              (machineSublist order (asgn ℓ.1))).length : ℝ)} ⊆ E₀ ∪ E_rest := by
        intro bs hbs
        obtain ⟨ℓ, hℓ⟩ := hbs
        refine Fin.cases ?_ (fun j => ?_) ℓ hℓ
        · intro h0
          exact Or.inl h0
        · intro hj
          refine Or.inr ⟨j, ?_⟩
          have hEq := hloop_succ bs j.1 j.2.le
          simpa only [Fin.val_succ, hEq] using hj
      have hpmf_cons : ∀ b₀ bs',
          (P (Fin.cons b₀ bs')).toReal =
          (samplePMF order.length k b₀).toReal * (P' bs').toReal := by
        intro b₀ bs'
        dsimp only [P, P']
        rw [pi_apply, pi_apply, Fin.prod_univ_succ, ENNReal.toReal_mul]
        simp
      have hbound0 : (P.toOuterMeasure E₀).toReal ≤ Real.exp (-((2 - Real.log 2) * (k : ℝ))) := by
        have hmarg : (P.toOuterMeasure E₀).toReal =
            ((samplePMF order.length k).toOuterMeasure
              {b₀ | Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
                ((roundStageCentralInput f k (thr 1) G₀ (sampledSublist order b₀)
                  (machineSublist order (asgn 0))).length : ℝ)}).toReal := by
          rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
            ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Fin order.length → Bool)),
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b₀ _ => ?_
          by_cases hb : Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
              ((roundStageCentralInput f k (thr 1) G₀ (sampledSublist order b₀)
                (machineSublist order (asgn 0))).length : ℝ)
          · simp only [E₀, Fin.consEquiv_apply, Set.mem_ofPred_eq, Fin.cons_zero, hb, ↓reduceIte]
            simp_rw [hpmf_cons, ← Finset.mul_sum, sum_toReal P', mul_one]
          · simp only [E₀, Fin.consEquiv_apply, Set.mem_ofPred_eq, Fin.cons_zero, hb, ↓reduceIte,
              Finset.sum_const_zero]
        rw [hmarg]
        exact stage_memory_tail hf horder (Or.inr (hpos 0 (Nat.succ_pos r))) (asgn 0)
      have hbound_rest : (P.toOuterMeasure E_rest).toReal ≤
          (r : ℝ) * Real.exp (-((2 - Real.log 2) * (k : ℝ))) := by
        rw [toOuterMeasure_apply_toReal,
          ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Fin order.length → Bool)),
          Fintype.sum_prod_type]
        have hrow : ∀ b₀ : Fin order.length → Bool,
            ∑ bs' : Fin r → Fin order.length → Bool,
              (@ite _ ((Fin.consEquiv (fun _ : Fin (r + 1) => Fin order.length → Bool)) (b₀, bs') ∈
                E_rest) (Classical.propDecidable _)
                (P ((Fin.consEquiv (fun _ : Fin (r + 1) => Fin order.length → Bool))
                  (b₀, bs'))).toReal 0) ≤
              (samplePMF order.length k b₀).toReal *
                ((r : ℝ) * Real.exp (-((2 - Real.log 2) * (k : ℝ)))) := by
          intro b₀
          have hrow_eq : ∑ bs' : Fin r → Fin order.length → Bool,
              (@ite _ ((Fin.consEquiv (fun _ : Fin (r + 1) => Fin order.length → Bool)) (b₀, bs') ∈
                E_rest) (Classical.propDecidable _)
                (P ((Fin.consEquiv (fun _ : Fin (r + 1) => Fin order.length → Bool))
                  (b₀, bs'))).toReal 0) =
              (samplePMF order.length k b₀).toReal *
                (P'.toOuterMeasure
                  {bs' | ∃ ℓ : Fin r,
                    Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
                      ((roundStageCentralInput f k (thr (ℓ.1 + 2))
                        (stageLoop f k order (fun j => thr (j + 1)) (fun j => asgn (j + 1))
                          bs' (nextG b₀) ℓ.1)
                        (sampledSublist order (bs' ℓ))
                        (machineSublist order (asgn (ℓ.1 + 1)))).length : ℝ)}).toReal := by
            rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
            refine Finset.sum_congr rfl fun bs' _ => ?_
            simp only [Fin.consEquiv_apply]
            have hmem : (Fin.cons b₀ bs' ∈ E_rest) ↔
                ∃ ℓ : Fin r, Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
                  ((roundStageCentralInput f k (thr (ℓ.1 + 2))
                    (stageLoop f k order (fun j => thr (j + 1)) (fun j => asgn (j + 1))
                      bs' (nextG b₀) ℓ.1)
                    (sampledSublist order (bs' ℓ))
                    (machineSublist order (asgn (ℓ.1 + 1)))).length : ℝ) := by
              simp [E_rest]
            by_cases hm : ∃ ℓ : Fin r, Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
                ((roundStageCentralInput f k (thr (ℓ.1 + 2))
                  (stageLoop f k order (fun j => thr (j + 1)) (fun j => asgn (j + 1))
                    bs' (nextG b₀) ℓ.1)
                  (sampledSublist order (bs' ℓ))
                  (machineSublist order (asgn (ℓ.1 + 1)))).length : ℝ)
            · simp only [Set.mem_ofPred_eq, hmem, hm, ↓reduceIte, hpmf_cons]
            · simp only [Set.mem_ofPred_eq, hmem, hm, ↓reduceIte, mul_zero]
          rw [hrow_eq]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact ih (nextG b₀) (fun j => thr (j + 1)) (fun j => asgn (j + 1))
            (fun ℓ hℓ => hpos (ℓ + 1) (Nat.succ_lt_succ hℓ))
        refine (Finset.sum_le_sum fun b₀ _ => hrow b₀).trans ?_
        rw [← Finset.sum_mul, sum_toReal (samplePMF order.length k), one_mul]
      have hunion_le : (P.toOuterMeasure
          {bs | ∃ ℓ : Fin (r + 1), Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
            ((roundStageCentralInput f k (thr (ℓ.1 + 1))
              (stageLoop f k order thr asgn bs G₀ ℓ.1)
              (sampledSublist order (bs ℓ))
              (machineSublist order (asgn ℓ.1))).length : ℝ)}).toReal ≤
          (P.toOuterMeasure E₀).toReal + (P.toOuterMeasure E_rest).toReal := by
        have h1 := P.toOuterMeasure.mono hsub
        have h2 := MeasureTheory.measure_union_le (μ := P.toOuterMeasure) E₀ E_rest
        have h3 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩)
          (h1.trans h2)
        rwa [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] at h3
      push_cast
      linarith
  set P_all := Cslib.Probability.PMF.pi (fun _ : Fin t => samplePMF order.length k)
  set E_good : Set (Fin t → Fin order.length → Bool) :=
    {bitsSeq | ∀ ℓ : Fin t,
      let samples : ℕ → List α := fun j =>
        if hj : j < t then sampledSublist order (bitsSeq ⟨j, hj⟩) else []
      let machines : ℕ → Fin m → List α := fun j => machineSublist order (assigns j)
      let G_prev := multiRoundAlgLoop f k thresholds samples machines ℓ.1
      ((roundStageCentralInput f k (thresholds (ℓ.1 + 1)) G_prev
        (sampledSublist order (bitsSeq ℓ)) (machines ℓ.1)).length : ℝ) ≤
        Real.sqrt ((order.length : ℝ) * (k : ℝ))}
  have hcompl := toOuterMeasure_toReal_add_compl P_all E_good
  have hloop_eq : ∀ (bs : Fin t → Fin order.length → Bool) (j : ℕ), j ≤ t →
      multiRoundAlgLoop f k thresholds
        (fun i => if hi : i < t then sampledSublist order (bs ⟨i, hi⟩) else [])
        (fun i => machineSublist order (assigns i)) j =
      stageLoop f k order thresholds assigns bs ∅ j := by
    intro bs j hj
    induction j with
    | zero =>
      rw [multiRoundAlgLoop_zero]
      rfl
    | succ j ihj =>
      have hjt : j < t := Nat.lt_of_succ_le hj
      rw [multiRoundAlgLoop_succ]
      conv_rhs => unfold stageLoop
      rw [dite_eq_left hjt, dite_eq_left hjt, ihj hjt.le]
  have hcompl_eq : E_goodᶜ =
      {bs | ∃ ℓ : Fin t,
        Real.sqrt ((order.length : ℝ) * (k : ℝ)) <
          ((roundStageCentralInput f k (thresholds (ℓ.1 + 1))
            (stageLoop f k order thresholds assigns bs ∅ ℓ.1)
            (sampledSublist order (bs ℓ))
            (machineSublist order (assigns ℓ.1))).length : ℝ)} := by
    ext bs
    simp only [E_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le]
    refine exists_congr fun ℓ => ?_
    rw [hloop_eq bs ℓ.1 ℓ.2.le]
  have hle := hbad t ∅ thresholds assigns hthr_pos
  rw [← hcompl_eq] at hle
  linarith

end Papers.arxiv_1810_01489
