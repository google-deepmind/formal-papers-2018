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

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Thresholding MapReduce Algorithms for Monotone Submodular Maximization (Section 2)

This module defines the cardinality-constrained monotone submodular maximization objective
and the core algorithms from Section 2 of Liu and Vondrak, *Submodular Optimization in the
MapReduce Model* (`arXiv:1810.01489`), building on `Cslib.Algorithms.Lean.Submodular.IsSubmodular`
and `Cslib.Algorithms.Lean.Submodular.marginalGain`.

## Main definitions

* `Papers.arxiv_1810_01489.optVal`: optimal value `OPT = max { f S | S ⊆ V, |S| ≤ k }`.
* `Papers.arxiv_1810_01489.thresholdGreedy`: Algorithm 1 (`alg:threshold-greedy`,
  `main.tex:109-128`).
* `Papers.arxiv_1810_01489.thresholdFilter`: Algorithm 2 (`alg:threshold-filter`,
  `main.tex:130-149`).
* `Papers.arxiv_1810_01489.twoRoundWithGuess`, `Papers.arxiv_1810_01489.twoRoundHalfAlg`:
  Algorithm 4 (`alg:one-half-two-round-with-guess`, `main.tex:171-191`).
* `Papers.arxiv_1810_01489.roundThreshold`, `Papers.arxiv_1810_01489.multiRoundAlg`:
  Algorithm 5 (`alg:t-rounds`, `main.tex:270-301`).

## Main results

* `Papers.arxiv_1810_01489.subset_thresholdGreedy`,
  `Papers.arxiv_1810_01489.card_thresholdGreedy_le`,
  `Papers.arxiv_1810_01489.gain_thresholdGreedy`,
  `Papers.arxiv_1810_01489.marginalGain_lt_of_notMem_thresholdGreedy`: postconditions of
  Algorithm 1.
* `Papers.arxiv_1810_01489.mem_thresholdFilter`: characterization of Algorithm 2.
* `Papers.arxiv_1810_01489.thresholdGreedyAdded_spec`: exact ordered trace of elements inserted
  by Algorithm 1, used in the multi-round analysis.

## References

* Paul Liu and Jan Vondrak, *Submodular Optimization in the MapReduce Model*, SOSA 2019 /
  `arXiv:1810.01489`, Section 2.
-/

public section

namespace Papers.arxiv_1810_01489

open Cslib.Algorithms.Lean.Submodular

/-! ## Cardinality-constrained optimal value -/

/-- Feasible subsets of `V` with cardinality at most `k`. -/
def feasibleSets {α : Type*} (V : Finset α) (k : ℕ) : Finset (Finset α) :=
  V.powerset.filter (fun S => S.card ≤ k)

theorem mem_feasibleSets {α : Type*} {V S : Finset α} {k : ℕ} :
    S ∈ feasibleSets V k ↔ S ⊆ V ∧ S.card ≤ k := by
  simp [feasibleSets]

theorem empty_mem_feasibleSets {α : Type*} (V : Finset α) (k : ℕ) :
    ∅ ∈ feasibleSets V k := by
  simp [feasibleSets]

/-- Optimal value `OPT := max_{S ⊆ V, |S| ≤ k} f(S)` (`main.tex:72-74`). -/
noncomputable def optVal {α : Type*} (f : Finset α → ℝ) (V : Finset α) (k : ℕ) : ℝ :=
  (feasibleSets V k).sup' ⟨∅, empty_mem_feasibleSets V k⟩ f

theorem le_optVal {α : Type*} {f : Finset α → ℝ} {V S : Finset α} {k : ℕ}
    (hSV : S ⊆ V) (hk : S.card ≤ k) : f S ≤ optVal f V k :=
  Finset.le_sup' f (mem_feasibleSets.mpr ⟨hSV, hk⟩)

theorem optVal_le {α : Type*} {f : Finset α → ℝ} {V : Finset α} {k : ℕ} {c : ℝ}
    (h : ∀ S ⊆ V, S.card ≤ k → f S ≤ c) : optVal f V k ≤ c :=
  Finset.sup'_le _ _ fun S hS => by
    obtain ⟨hSV, hk⟩ := mem_feasibleSets.mp hS
    exact h S hSV hk

theorem exists_optSet {α : Type*} (f : Finset α → ℝ) (V : Finset α) (k : ℕ) :
    ∃ O, O ⊆ V ∧ O.card ≤ k ∧ f O = optVal f V k := by
  obtain ⟨O, hO, hEq⟩ := Finset.exists_mem_eq_sup' ⟨∅, empty_mem_feasibleSets V k⟩ f
  obtain ⟨hOV, hk⟩ := mem_feasibleSets.mp hO
  exact ⟨O, hOV, hk, hEq.symm⟩

theorem empty_le_optVal {α : Type*} (f : Finset α → ℝ) (V : Finset α) (k : ℕ) :
    f ∅ ≤ optVal f V k :=
  le_optVal (Finset.empty_subset V) (Nat.zero_le k)

theorem optVal_nonneg {α : Type*} {f : Finset α → ℝ} (hf0 : 0 ≤ f ∅) (V : Finset α) (k : ℕ) :
    0 ≤ optVal f V k :=
  hf0.trans (empty_le_optVal f V k)

theorem singleton_le_optVal {α : Type*} {f : Finset α → ℝ} {V : Finset α} {k : ℕ}
    (hk : 1 ≤ k) {e : α} (he : e ∈ V) : f {e} ≤ optVal f V k :=
  le_optVal (Finset.singleton_subset_iff.mpr he) (by simpa using hk)

/-! ## Algorithm 1: `ThresholdGreedy` (`alg:threshold-greedy`) -/

/-- One step of `ThresholdGreedy`: insert `e` into `G` if `marginalGain f G e ≥ τ` and `|G| < k`. -/
noncomputable def thresholdGreedyStep {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α) (e : α) : Finset α :=
  @ite _ (τ ≤ marginalGain f G e ∧ G.card < k) (Classical.dec _) (insert e G) G

/-- **Algorithm 1 (`ThresholdGreedy`)** (`main.tex:109-128`, Algorithm `alg:threshold-greedy`):
Scans `S` in order, starting from `G`, adding each `e` with marginal gain at least `τ`
while the solution cardinality stays below `k`. -/
noncomputable def thresholdGreedy {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (S : List α) (G : Finset α) (τ : ℝ) : Finset α :=
  S.foldl (thresholdGreedyStep f k τ) G

@[simp] theorem thresholdGreedy_nil {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (G : Finset α) (τ : ℝ) :
    thresholdGreedy f k [] G τ = G := by rfl

theorem thresholdGreedy_cons {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (e : α) (S : List α) (G : Finset α) (τ : ℝ) :
    thresholdGreedy f k (e :: S) G τ =
      thresholdGreedy f k S (thresholdGreedyStep f k τ G e) τ := by rfl

theorem thresholdGreedy_append {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (S₁ S₂ : List α) (G : Finset α) (τ : ℝ) :
    thresholdGreedy f k (S₁ ++ S₂) G τ =
      thresholdGreedy f k S₂ (thresholdGreedy f k S₁ G τ) τ := by
  simp [thresholdGreedy, List.foldl_append]

theorem thresholdGreedyStep_of_pos {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {k : ℕ} {τ : ℝ} {G : Finset α} {e : α}
    (h : τ ≤ marginalGain f G e ∧ G.card < k) :
    thresholdGreedyStep f k τ G e = insert e G := by
  unfold thresholdGreedyStep
  simp [h]

theorem thresholdGreedyStep_of_neg {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {k : ℕ} {τ : ℝ} {G : Finset α} {e : α}
    (h : ¬(τ ≤ marginalGain f G e ∧ G.card < k)) :
    thresholdGreedyStep f k τ G e = G := by
  unfold thresholdGreedyStep
  simp [h]

theorem subset_thresholdGreedyStep {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α) (e : α) :
    G ⊆ thresholdGreedyStep f k τ G e := by
  by_cases h : τ ≤ marginalGain f G e ∧ G.card < k
  · rw [thresholdGreedyStep_of_pos h]
    exact Finset.subset_insert e G
  · rw [thresholdGreedyStep_of_neg h]

theorem subset_thresholdGreedy {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (S : List α) (G : Finset α) (τ : ℝ) :
    G ⊆ thresholdGreedy f k S G τ := by
  induction S generalizing G with
  | nil => exact Finset.Subset.refl G
  | cons e S ih =>
    exact (subset_thresholdGreedyStep f k τ G e).trans (ih _)

theorem thresholdGreedy_subset_union {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (S : List α) (G : Finset α) (τ : ℝ) :
    thresholdGreedy f k S G τ ⊆ G ∪ S.toFinset := by
  induction S generalizing G with
  | nil => simp
  | cons e S ih =>
    rw [thresholdGreedy_cons]
    refine (ih _).trans ?_
    have hstep : thresholdGreedyStep f k τ G e ⊆ insert e G := by
      by_cases h : τ ≤ marginalGain f G e ∧ G.card < k
      · rw [thresholdGreedyStep_of_pos h]
      · rw [thresholdGreedyStep_of_neg h]
        exact Finset.subset_insert e G
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_insert.mp (hstep hx1) with rfl | hxG
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ hxG
    · exact Finset.mem_union_right _ (by simpa using Or.inr hx2)

theorem card_thresholdGreedyStep_le {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) {k : ℕ} (τ : ℝ) {G : Finset α} (hG : G.card ≤ k) (e : α) :
    (thresholdGreedyStep f k τ G e).card ≤ k := by
  by_cases h : τ ≤ marginalGain f G e ∧ G.card < k
  · rw [thresholdGreedyStep_of_pos h]
    exact (Finset.card_insert_le e G).trans h.2
  · rw [thresholdGreedyStep_of_neg h]
    exact hG

theorem card_thresholdGreedy_le {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) {k : ℕ} (S : List α) {G : Finset α} (hG : G.card ≤ k) (τ : ℝ) :
    (thresholdGreedy f k S G τ).card ≤ k := by
  induction S generalizing G with
  | nil => exact hG
  | cons e S ih =>
    exact ih (card_thresholdGreedyStep_le f τ hG e)

theorem thresholdGreedy_eq_of_card_ge {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) {k : ℕ} (S : List α) {G : Finset α} (hG : k ≤ G.card) (τ : ℝ) :
    thresholdGreedy f k S G τ = G := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    rw [thresholdGreedy_cons, thresholdGreedyStep_of_neg (fun h => by omega)]
    exact ih

theorem gain_thresholdGreedyStep {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α) (e : α) :
    f G + (((thresholdGreedyStep f k τ G e).card - G.card : ℕ) : ℝ) * τ ≤
      f (thresholdGreedyStep f k τ G e) := by
  by_cases h : τ ≤ marginalGain f G e ∧ G.card < k
  · rw [thresholdGreedyStep_of_pos h]
    by_cases he : e ∈ G
    · rw [Finset.insert_eq_of_mem he]
      simp
    · rw [Finset.card_insert_of_notMem he]
      simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
      have hmg : τ ≤ f (insert e G) - f G := h.1
      linarith
  · rw [thresholdGreedyStep_of_neg h]
    simp

theorem gain_thresholdGreedy {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (S : List α) (G : Finset α) (τ : ℝ) :
    f G + (((thresholdGreedy f k S G τ).card - G.card : ℕ) : ℝ) * τ ≤
      f (thresholdGreedy f k S G τ) := by
  induction S generalizing G with
  | nil => simp
  | cons e S ih =>
    rw [thresholdGreedy_cons]
    set G₁ := thresholdGreedyStep f k τ G e
    have h1 := gain_thresholdGreedyStep f k τ G e
    have h2 := ih G₁
    have hcard1 : G.card ≤ G₁.card := Finset.card_le_card (subset_thresholdGreedyStep f k τ G e)
    have hcard2 : G₁.card ≤ (thresholdGreedy f k S G₁ τ).card :=
      Finset.card_le_card (subset_thresholdGreedy f k S G₁ τ)
    have hsub : ((thresholdGreedy f k S G₁ τ).card - G.card : ℕ) =
        ((thresholdGreedy f k S G₁ τ).card - G₁.card) + (G₁.card - G.card) := by
      omega
    rw [hsub, Nat.cast_add, add_mul]
    linarith

/-- If `ThresholdGreedy` terminates with cardinality strictly less than `k`, then every scanned
element `e ∈ S` not placed in `G'` has marginal gain strictly less than `τ` with respect to `G'`. -/
theorem marginalGain_lt_of_notMem_thresholdGreedy {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) {k : ℕ} (S : List α) (G : Finset α) (τ : ℝ)
    (hcard : (thresholdGreedy f k S G τ).card < k) {e : α} (heS : e ∈ S)
    (heG : e ∉ thresholdGreedy f k S G τ) :
    marginalGain f (thresholdGreedy f k S G τ) e < τ := by
  induction S generalizing G with
  | nil => cases heS
  | cons x S ih =>
    rw [thresholdGreedy_cons] at hcard heG ⊢
    rcases List.mem_cons.mp heS with rfl | heS'
    · have hsub : thresholdGreedyStep f k τ G e ⊆
          thresholdGreedy f k S (thresholdGreedyStep f k τ G e) τ :=
        subset_thresholdGreedy f k S _ τ
      have hGsub : G ⊆ thresholdGreedy f k S (thresholdGreedyStep f k τ G e) τ :=
        (subset_thresholdGreedyStep f k τ G e).trans hsub
      have hcardG : G.card < k := (Finset.card_le_card hGsub).trans_lt hcard
      have hlt : marginalGain f G e < τ := by
        by_contra hge
        push Not at hge
        have hmem_step : e ∈ thresholdGreedyStep f k τ G e := by
          rw [thresholdGreedyStep_of_pos ⟨hge, hcardG⟩]
          exact Finset.mem_insert_self e G
        exact heG (hsub hmem_step)
      exact (hf.marginalGain_le e hGsub heG).trans_lt hlt
    · exact ih _ hcard heS' heG

/-- Ordered trace of elements newly inserted by `ThresholdGreedy` (in insertion order). -/
noncomputable def thresholdGreedyAdded {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (S : List α) (G : Finset α) (τ : ℝ) : List α :=
  match S with
  | [] => []
  | e :: rest =>
    @ite _ (τ ≤ marginalGain f G e ∧ G.card < k) (Classical.dec _)
      (if e ∈ G then thresholdGreedyAdded f k rest G τ
       else e :: thresholdGreedyAdded f k rest (insert e G) τ)
      (thresholdGreedyAdded f k rest G τ)

theorem thresholdGreedyAdded_spec {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (S : List α) (G : Finset α) (τ : ℝ) :
    let added := thresholdGreedyAdded f k S G τ
    added.Nodup ∧
      (∀ x ∈ added, x ∉ G) ∧
      thresholdGreedy f k S G τ = G ∪ added.toFinset ∧
      ∀ (i : ℕ) (hi : i < added.length),
        τ ≤ marginalGain f (G ∪ (added.take i).toFinset) added[i] := by
  induction S generalizing G with
  | nil =>
    simp [thresholdGreedyAdded]
  | cons e rest ih =>
    dsimp only
    rw [thresholdGreedy_cons]
    by_cases hcond : τ ≤ marginalGain f G e ∧ G.card < k
    · by_cases heG : e ∈ G
      · have hadded : thresholdGreedyAdded f k (e :: rest) G τ =
            thresholdGreedyAdded f k rest G τ := by
          conv_lhs => unfold thresholdGreedyAdded
          simp [hcond, heG]
        rw [hadded, thresholdGreedyStep_of_pos hcond, Finset.insert_eq_of_mem heG]
        exact ih G
      · have hadded : thresholdGreedyAdded f k (e :: rest) G τ =
            e :: thresholdGreedyAdded f k rest (insert e G) τ := by
          conv_lhs => unfold thresholdGreedyAdded
          simp [hcond, heG]
        rw [hadded, thresholdGreedyStep_of_pos hcond]
        obtain ⟨hnodup, hdisj, hunion, hmarg⟩ := ih (insert e G)
        refine ⟨List.nodup_cons.mpr ⟨fun hmem => hdisj e hmem (Finset.mem_insert_self e G),
          hnodup⟩, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact heG
          · exact fun hxG => hdisj x hx' (Finset.mem_insert_of_mem hxG)
        · rw [hunion, List.toFinset_cons]
          ext x
          simp
        · intro i hi
          cases i with
          | zero =>
            simpa using hcond.1
          | succ j =>
            have hj : j < (thresholdGreedyAdded f k rest (insert e G) τ).length := by
              simpa using hi
            have hset : G ∪ (List.take (j + 1)
                (e :: thresholdGreedyAdded f k rest (insert e G) τ)).toFinset =
                insert e G ∪
                  (List.take j (thresholdGreedyAdded f k rest (insert e G) τ)).toFinset := by
              ext x
              simp [List.take_succ_cons]
            rw [hset]
            simpa using hmarg j hj
    · have hadded : thresholdGreedyAdded f k (e :: rest) G τ =
          thresholdGreedyAdded f k rest G τ := by
        conv_lhs => unfold thresholdGreedyAdded
        simp [hcond]
      rw [hadded, thresholdGreedyStep_of_neg hcond]
      exact ih G

/-! ## Algorithm 2: `ThresholdFilter` (`alg:threshold-filter`) -/

/-- **Algorithm 2 (`ThresholdFilter`)** (`main.tex:130-149`, Algorithm `alg:threshold-filter`):
Retains all elements `e ∈ S` whose marginal gain with respect to `G` is at least `τ`. -/
noncomputable def thresholdFilter {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (S : List α) (G : Finset α) (τ : ℝ) : List α :=
  S.filter (fun e => @decide (τ ≤ marginalGain f G e) (Classical.dec _))

theorem mem_thresholdFilter {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {S : List α} {G : Finset α} {τ : ℝ} {e : α} :
    e ∈ thresholdFilter f S G τ ↔ e ∈ S ∧ τ ≤ marginalGain f G e := by
  simp [thresholdFilter]

theorem thresholdFilter_sublist {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (S : List α) (G : Finset α) (τ : ℝ) :
    (thresholdFilter f S G τ).Sublist S :=
  List.filter_sublist

theorem thresholdFilter_nodup {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) {S : List α} (hS : S.Nodup) (G : Finset α) (τ : ℝ) :
    (thresholdFilter f S G τ).Nodup :=
  hS.sublist (thresholdFilter_sublist f S G τ)

/-! ## Algorithm 4 & Algorithm 5: 2-round and `2t`-round MapReduce algorithms -/

/-- Round-1 message `R_i` sent by machine `M_i` to the central machine `C` in a single
threshold stage starting from partial solution `G` with threshold `τ`. -/
noncomputable def roundStageMachineMsg {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α)
    (sample : List α) (machineElems : List α) : List α :=
  let G₀ := thresholdGreedy f k sample G τ
  if G₀.card < k then thresholdFilter f machineElems G₀ τ else []

/-- Concatenated messages `⋃_i R_i` received by the central machine `C` in a threshold stage. -/
noncomputable def roundStageCentralInput {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α)
    (sample : List α) (machines : Fin m → List α) : List α :=
  (List.finRange m).flatMap (fun i => roundStageMachineMsg f k τ G sample (machines i))

/-- One 2-round MapReduce threshold stage: Round 1 runs `ThresholdGreedy` on `sample` and
`ThresholdFilter` in parallel on each machine `M_i`; Round 2 completes `ThresholdGreedy` on `C`. -/
noncomputable def roundStage {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α)
    (sample : List α) (machines : Fin m → List α) : Finset α :=
  let G₀ := thresholdGreedy f k sample G τ
  thresholdGreedy f k (roundStageCentralInput f k τ G sample machines) G₀ τ

/-- **Algorithm 4** (`main.tex:171-191`, Algorithm `alg:one-half-two-round-with-guess`)
parameterized by an arbitrary threshold `τ`. -/
noncomputable def twoRoundWithGuess {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ)
    (sample : List α) (machines : Fin m → List α) : Finset α :=
  roundStage f k τ ∅ sample machines

/-- **Algorithm 4** (`main.tex:171-191`, Algorithm `alg:one-half-two-round-with-guess`)
with the exact threshold `τ = OPT / (2k)`. -/
noncomputable def twoRoundHalfAlg {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (V : Finset α) (k : ℕ)
    (sample : List α) (machines : Fin m → List α) : Finset α :=
  twoRoundWithGuess f k (optVal f V k / (2 * (k : ℝ))) sample machines

/-- Threshold schedule `α_ℓ = (1 - 1 / (t + 1))^ℓ · (OPT / k)` for `1 ≤ ℓ ≤ t`
(`main.tex:243`). -/
noncomputable def roundThreshold (t : ℕ) (OPT : ℝ) (k ℓ : ℕ) : ℝ :=
  (1 - 1 / ((t : ℝ) + 1)) ^ ℓ * (OPT / (k : ℝ))

theorem roundThreshold_one_one (OPT : ℝ) (k : ℕ) :
    roundThreshold 1 OPT k 1 = OPT / (2 * (k : ℝ)) := by
  unfold roundThreshold
  ring

theorem roundThreshold_antitone {t : ℕ} {OPT : ℝ} (hOPT : 0 ≤ OPT) (k : ℕ)
    {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    roundThreshold t OPT k ℓ₂ ≤ roundThreshold t OPT k ℓ₁ := by
  unfold roundThreshold
  have hbase_nonneg : 0 ≤ 1 - 1 / ((t : ℝ) + 1) := by
    have ht : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hdiv : 1 / ((t : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ ht (by linarith)
    linarith
  have hbase_le_one : 1 - 1 / ((t : ℝ) + 1) ≤ 1 := by
    have hdiv : 0 ≤ 1 / ((t : ℝ) + 1) := div_nonneg zero_le_one (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hbase_nonneg hbase_le_one hℓ)
    (div_nonneg hOPT (Nat.cast_nonneg k))

/-- Inductive `ℓ`-stage execution of Algorithm 5 with threshold schedule `thresholds`. -/
noncomputable def multiRoundAlgLoop {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (thresholds : ℕ → ℝ)
    (samples : ℕ → List α) (machines : ℕ → Fin m → List α) : ℕ → Finset α
  | 0 => ∅
  | ℓ + 1 =>
    roundStage f k (thresholds (ℓ + 1))
      (multiRoundAlgLoop f k thresholds samples machines ℓ)
      (samples ℓ) (machines ℓ)

/-- **Algorithm 5** (`main.tex:270-301`, Algorithm `alg:t-rounds`):
`2t`-round MapReduce thresholding algorithm using thresholds `α_1, …, α_t`. -/
noncomputable def multiRoundAlg {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (V : Finset α) (k t : ℕ)
    (samples : ℕ → List α) (machines : ℕ → Fin m → List α) : Finset α :=
  multiRoundAlgLoop f k (roundThreshold t (optVal f V k) k) samples machines t

/-! ## Structural equation lemmas -/

theorem roundStageMachineMsg_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α)
    (sample : List α) (machineElems : List α) :
    roundStageMachineMsg f k τ G sample machineElems =
      if (thresholdGreedy f k sample G τ).card < k then
        thresholdFilter f machineElems (thresholdGreedy f k sample G τ) τ
      else [] := by rfl

theorem roundStageCentralInput_eq {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α)
    (sample : List α) (machines : Fin m → List α) :
    roundStageCentralInput f k τ G sample machines =
      (List.finRange m).flatMap (fun i => roundStageMachineMsg f k τ G sample (machines i)) := by
  rfl

theorem roundStage_eq {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α)
    (sample : List α) (machines : Fin m → List α) :
    roundStage f k τ G sample machines =
      thresholdGreedy f k (roundStageCentralInput f k τ G sample machines)
        (thresholdGreedy f k sample G τ) τ := by rfl

theorem twoRoundWithGuess_eq {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ)
    (sample : List α) (machines : Fin m → List α) :
    twoRoundWithGuess f k τ sample machines = roundStage f k τ ∅ sample machines := by rfl

theorem twoRoundHalfAlg_eq {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (V : Finset α) (k : ℕ)
    (sample : List α) (machines : Fin m → List α) :
    twoRoundHalfAlg f V k sample machines =
      twoRoundWithGuess f k (optVal f V k / (2 * (k : ℝ))) sample machines := by rfl

theorem roundThreshold_eq (t : ℕ) (OPT : ℝ) (k ℓ : ℕ) :
    roundThreshold t OPT k ℓ = (1 - 1 / ((t : ℝ) + 1)) ^ ℓ * (OPT / (k : ℝ)) := by rfl

@[simp] theorem multiRoundAlgLoop_zero {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (thresholds : ℕ → ℝ)
    (samples : ℕ → List α) (machines : ℕ → Fin m → List α) :
    multiRoundAlgLoop f k thresholds samples machines 0 = ∅ := by rfl

theorem multiRoundAlgLoop_succ {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (thresholds : ℕ → ℝ)
    (samples : ℕ → List α) (machines : ℕ → Fin m → List α) (ℓ : ℕ) :
    multiRoundAlgLoop f k thresholds samples machines (ℓ + 1) =
      roundStage f k (thresholds (ℓ + 1))
        (multiRoundAlgLoop f k thresholds samples machines ℓ)
        (samples ℓ) (machines ℓ) := by rfl

theorem multiRoundAlg_eq {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (V : Finset α) (k t : ℕ)
    (samples : ℕ → List α) (machines : ℕ → Fin m → List α) :
    multiRoundAlg f V k t samples machines =
      multiRoundAlgLoop f k (roundThreshold t (optVal f V k) k) samples machines t := by rfl

theorem thresholdFilter_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (S : List α) (G : Finset α) (τ : ℝ) :
    thresholdFilter f S G τ =
      S.filter (fun e => @decide (τ ≤ marginalGain f G e) (Classical.dec _)) := by rfl

/-! ## Key structural properties of `roundStage` -/

theorem subset_roundStage {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (τ : ℝ) (G : Finset α)
    (sample : List α) (machines : Fin m → List α) :
    G ⊆ roundStage f k τ G sample machines :=
  (subset_thresholdGreedy f k sample G τ).trans (subset_thresholdGreedy f k _ _ τ)

theorem card_roundStage_le {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) {k : ℕ} (τ : ℝ) {G : Finset α} (hG : G.card ≤ k)
    (sample : List α) (machines : Fin m → List α) :
    (roundStage f k τ G sample machines).card ≤ k :=
  card_thresholdGreedy_le f _ (card_thresholdGreedy_le f sample hG τ) τ

theorem roundStage_subset_ground {α : Type*} [DecidableEq α] {m : ℕ}
    {f : Finset α → ℝ} {V : Finset α} {k : ℕ} {τ : ℝ} {G : Finset α}
    (hGV : G ⊆ V) {sample : List α} (hSV : ∀ e ∈ sample, e ∈ V)
    {machines : Fin m → List α} (hMV : ∀ i, ∀ e ∈ machines i, e ∈ V) :
    roundStage f k τ G sample machines ⊆ V := by
  have hG0 : thresholdGreedy f k sample G τ ⊆ V := by
    refine (thresholdGreedy_subset_union f k sample G τ).trans ?_
    refine Finset.union_subset hGV ?_
    intro x hx
    exact hSV x (List.mem_toFinset.mp hx)
  refine (thresholdGreedy_subset_union f k _ _ τ).trans (Finset.union_subset hG0 ?_)
  intro x hx
  have hx' := List.mem_toFinset.mp hx
  unfold roundStageCentralInput at hx'
  rw [List.mem_flatMap] at hx'
  obtain ⟨i, _, hxi⟩ := hx'
  unfold roundStageMachineMsg at hxi
  dsimp only at hxi
  split_ifs at hxi with hcard
  · exact hMV i x (mem_thresholdFilter.mp hxi).1
  · simp at hxi

/-- If a `roundStage` terminates with cardinality `< k` and the machine partition covers `V`,
then every element `e ∈ V \ G'` has marginal gain strictly less than `τ` with respect to `G'`. -/
theorem marginalGain_lt_of_roundStage_card_lt {α : Type*} [DecidableEq α] {m : ℕ}
    {f : Finset α → ℝ} (hf : IsSubmodular f) {V : Finset α} {k : ℕ} {τ : ℝ} {G : Finset α}
    {sample : List α} {machines : Fin m → List α}
    (hcover : ∀ e ∈ V, ∃ i : Fin m, e ∈ machines i)
    (hcard : (roundStage f k τ G sample machines).card < k)
    {e : α} (heV : e ∈ V) (heG : e ∉ roundStage f k τ G sample machines) :
    marginalGain f (roundStage f k τ G sample machines) e < τ := by
  set G₀ := thresholdGreedy f k sample G τ
  set R := roundStageCentralInput f k τ G sample machines
  set G' := thresholdGreedy f k R G₀ τ
  have hG0_sub : G₀ ⊆ G' := subset_thresholdGreedy f k R G₀ τ
  have hG0_card : G₀.card < k := (Finset.card_le_card hG0_sub).trans_lt hcard
  obtain ⟨i, hei⟩ := hcover e heV
  by_cases hmarg : τ ≤ marginalGain f G₀ e
  · have heR : e ∈ R := by
      dsimp only [R]
      unfold roundStageCentralInput
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_finRange i, ?_⟩
      unfold roundStageMachineMsg
      dsimp only
      rw [ite_eq_left hG0_card]
      exact mem_thresholdFilter.mpr ⟨hei, hmarg⟩
    exact marginalGain_lt_of_notMem_thresholdGreedy hf R G₀ τ hcard heR heG
  · push Not at hmarg
    exact (hf.marginalGain_le e hG0_sub heG).trans_lt hmarg

end Papers.arxiv_1810_01489
