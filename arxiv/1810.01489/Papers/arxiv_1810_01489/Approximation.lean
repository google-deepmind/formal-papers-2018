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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_1810_01489.Algorithms
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Approximation Guarantees (Sections 2.1 and 2.2)

This module proves the deterministic approximation ratios of the 2-round and `2t`-round
thresholding MapReduce algorithms from Section 2 of Liu and Vondrak,
*Submodular Optimization in the MapReduce Model* (`arXiv:1810.01489`):

1. **Lemma `lem:half-apx`** (`main.tex:194-207`): Algorithm 4 (`twoRoundHalfAlg`) achieves a
   `1/2`-approximation, generalized to `min (k τ) (OPT - k τ)` for any threshold `τ ≥ 0`.
2. **Multi-round Lemma** (`main.tex:247-264`): Algorithm 5 (`multiRoundAlg`) achieves a
   `1 - (1 - 1 / (t + 1))^t`-approximation in `2t` rounds, which converges to `1 - 1/e` as
   `t → ∞`.

## Main results

* `Papers.arxiv_1810_01489.twoRoundWithGuess_approx_general`: parameterized approximation
  bound `min (k * τ) (OPT - k * τ) ≤ f G` for any `τ ≥ 0`.
* `Papers.arxiv_1810_01489.twoRoundHalfAlg_approx`: Lemma `lem:half-apx` (`main.tex:194-207`).
* `Papers.arxiv_1810_01489.multiRoundAlg_approx`: Lemma at `main.tex:247-264`.
* `Papers.arxiv_1810_01489.multiRoundFactor_tendsto`: convergence of
  `1 - (1 - 1 / (t + 1))^t` to `1 - exp (-1)` (`main.tex:240`).

## References

* Paul Liu and Jan Vondrak, *Submodular Optimization in the MapReduce Model*, SOSA 2019 /
  `arXiv:1810.01489`, Sections 2.1 and 2.2.
-/

public section

namespace Papers.arxiv_1810_01489

open Cslib.Algorithms.Lean.Submodular Filter Topology

/-! ## General threshold approximation and Lemma `lem:half-apx` (Section 2.1) -/

/-- General threshold guarantee for `twoRoundWithGuess`: for any threshold `τ ≥ 0`,
if the machine partition covers `V`, the returned set `G` satisfies
`min (k * τ) (optVal f V k - k * τ) ≤ f G`. -/
theorem twoRoundWithGuess_approx_general {α : Type*} [DecidableEq α] {m : ℕ}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {V : Finset α} {k : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {sample : List α} {machines : Fin m → List α}
    (hcover : ∀ e ∈ V, ∃ i : Fin m, e ∈ machines i) :
    min ((k : ℝ) * τ) (optVal f V k - (k : ℝ) * τ) ≤
      f (twoRoundWithGuess f k τ sample machines) := by
  set G₀ := thresholdGreedy f k sample ∅ τ
  set R := roundStageCentralInput f k τ ∅ sample machines
  set G := twoRoundWithGuess f k τ sample machines
  have hG_stage : G = roundStage f k τ ∅ sample machines :=
    twoRoundWithGuess_eq f k τ sample machines
  have hG_eq : G = thresholdGreedy f k R G₀ τ :=
    hG_stage.trans (roundStage_eq f k τ ∅ sample machines)
  have hG_card : G.card ≤ k := hG_stage ▸ card_roundStage_le f τ (by simp) sample machines
  rcases hG_card.eq_or_lt with hcard_eq | hcard_lt
  · refine min_le_of_left_le ?_
    have h1 := gain_thresholdGreedy f k sample ∅ τ
    have h2 := gain_thresholdGreedy f k R G₀ τ
    have hsub : G₀.card ≤ G.card := hG_eq ▸ Finset.card_le_card (subset_thresholdGreedy f k R G₀ τ)
    rw [hG_eq] at hcard_eq hsub ⊢
    simp only [Finset.card_empty, Nat.sub_zero] at h1
    have hadd : ((thresholdGreedy f k R G₀ τ).card - G₀.card : ℕ) + G₀.card = k := by omega
    have hcast : (((thresholdGreedy f k R G₀ τ).card - G₀.card : ℕ) : ℝ) + (G₀.card : ℝ) =
        (k : ℝ) := by exact_mod_cast hadd
    nlinarith
  · refine min_le_of_right_le ?_
    obtain ⟨O, hOV, hOk, hOf⟩ := exists_optSet f V k
    have hsubm : f O - f G ≤ ∑ e ∈ O \ G, marginalGain f G e :=
      hf.sub_le_sum_marginalGain_of_monotone hmono G O
    have hsum_le : ∑ e ∈ O \ G, marginalGain f G e ≤ ((O \ G).card : ℝ) * τ := by
      calc ∑ e ∈ O \ G, marginalGain f G e
          ≤ ∑ _e ∈ O \ G, τ := by
            refine Finset.sum_le_sum fun e he => ?_
            obtain ⟨heO, heG⟩ := Finset.mem_sdiff.mp he
            rw [hG_stage] at heG hcard_lt ⊢
            exact (marginalGain_lt_of_roundStage_card_lt hf hcover hcard_lt (hOV heO) heG).le
        _ = ((O \ G).card : ℝ) * τ := by simp
    have hcard_sdiff : ((O \ G).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hOk
    have hmul : ((O \ G).card : ℝ) * τ ≤ (k : ℝ) * τ :=
      mul_le_mul_of_nonneg_right hcard_sdiff hτ
    linarith

/-- **Lemma `lem:half-apx`** (`main.tex:194-207`):
Algorithm 4 (`twoRoundHalfAlg`) returns a set `G` of cardinality at most `k` with
`f G ≥ (1 / 2) * OPT`. -/
theorem twoRoundHalfAlg_approx {α : Type*} [DecidableEq α] {m : ℕ}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {V : Finset α} {k : ℕ} {sample : List α} {machines : Fin m → List α}
    (hcover : ∀ e ∈ V, ∃ i : Fin m, e ∈ machines i) :
    (twoRoundHalfAlg f V k sample machines).card ≤ k ∧
      (1 / 2 : ℝ) * optVal f V k ≤ f (twoRoundHalfAlg f V k sample machines) := by
  rw [twoRoundHalfAlg_eq]
  have hcard : (twoRoundWithGuess f k (optVal f V k / (2 * (k : ℝ))) sample machines).card ≤ k := by
    rw [twoRoundWithGuess_eq]
    exact card_roundStage_le f _ (by simp) sample machines
  refine ⟨hcard, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hG_empty :
        twoRoundWithGuess f 0 (optVal f V 0 / (2 * ((0 : ℕ) : ℝ))) sample machines = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hOPT_eq : optVal f V 0 = f ∅ := by
      apply le_antisymm
      · refine optVal_le fun S _ hS => ?_
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)]
      · exact empty_le_optVal f V 0
    rw [hG_empty, hOPT_eq]
    linarith
  · have hOPT : 0 ≤ optVal f V k := optVal_nonneg hf0 V k
    have hτ : 0 ≤ optVal f V k / (2 * (k : ℝ)) := by positivity
    have hgen := twoRoundWithGuess_approx_general (k := k) (sample := sample) hf hmono hf0 hτ hcover
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hktau : (k : ℝ) * (optVal f V k / (2 * (k : ℝ))) = (1 / 2 : ℝ) * optVal f V k := by
      field_simp [hk_ne]
    have hsub : optVal f V k - (1 / 2 : ℝ) * optVal f V k =
        (1 / 2 : ℝ) * optVal f V k := by ring
    rw [hktau, hsub, min_self] at hgen
    exact hgen

/-! ## Multi-round trace and piecewise-linear prefix interpolation (Section 2.2) -/

/-- Ordered trace of elements inserted across `ℓ` stages of Algorithm 5. -/
private noncomputable def multiRoundTrace {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (thresholds : ℕ → ℝ)
    (samples : ℕ → List α) (machines : ℕ → Fin m → List α) : ℕ → List α
  | 0 => []
  | ℓ + 1 =>
    let G := multiRoundAlgLoop f k thresholds samples machines ℓ
    let τ := thresholds (ℓ + 1)
    let a₁ := thresholdGreedyAdded f k (samples ℓ) G τ
    let G₀ := thresholdGreedy f k (samples ℓ) G τ
    let R := roundStageCentralInput f k τ G (samples ℓ) (machines ℓ)
    let a₂ := thresholdGreedyAdded f k R G₀ τ
    multiRoundTrace f k thresholds samples machines ℓ ++ a₁ ++ a₂

private theorem multiRoundTrace_prefix {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (thresholds : ℕ → ℝ)
    (samples : ℕ → List α) (machines : ℕ → Fin m → List α)
    {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    (multiRoundTrace f k thresholds samples machines ℓ₁) <+:
      multiRoundTrace f k thresholds samples machines ℓ₂ := by
  induction hℓ with
  | refl => exact List.prefix_rfl
  | @step n _ ih =>
    refine ih.trans ?_
    change multiRoundTrace f k thresholds samples machines n <+:
      multiRoundTrace f k thresholds samples machines n ++ _ ++ _
    rw [List.append_assoc]
    exact List.prefix_append _ _

private theorem multiRoundTrace_spec {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (thresholds : ℕ → ℝ)
    (samples : ℕ → List α) (machines : ℕ → Fin m → List α)
    (hanti : ∀ ℓ₁ ℓ₂, 1 ≤ ℓ₁ → ℓ₁ ≤ ℓ₂ → thresholds ℓ₂ ≤ thresholds ℓ₁) :
    ∀ ℓ : ℕ,
      let L := multiRoundTrace f k thresholds samples machines ℓ
      L.Nodup ∧
        multiRoundAlgLoop f k thresholds samples machines ℓ = L.toFinset ∧
        ∀ (i : ℕ) (hi : i < L.length),
          1 ≤ ℓ → thresholds ℓ ≤ marginalGain f (L.take i).toFinset L[i] := by
  intro ℓ
  induction ℓ with
  | zero =>
    simp [multiRoundTrace]
  | succ ℓ ih =>
    dsimp only at ih ⊢
    obtain ⟨hnodup_prev, hloop_prev, hmarg_prev⟩ := ih
    set Lprev := multiRoundTrace f k thresholds samples machines ℓ
    set G := multiRoundAlgLoop f k thresholds samples machines ℓ
    set τ := thresholds (ℓ + 1)
    set a₁ := thresholdGreedyAdded f k (samples ℓ) G τ
    set G₀ := thresholdGreedy f k (samples ℓ) G τ
    set R := roundStageCentralInput f k τ G (samples ℓ) (machines ℓ)
    set a₂ := thresholdGreedyAdded f k R G₀ τ
    obtain ⟨hn1, hd1, hu1, hm1⟩ := thresholdGreedyAdded_spec f k (samples ℓ) G τ
    obtain ⟨hn2, hd2, hu2, hm2⟩ := thresholdGreedyAdded_spec f k R G₀ τ
    have hdisj1 : ∀ x ∈ Lprev, x ∉ a₁ := fun x hx hxa =>
      hd1 x hxa (hloop_prev.symm ▸ List.mem_toFinset.mpr hx)
    have hnodup_1 : (Lprev ++ a₁).Nodup :=
      List.nodup_append.mpr ⟨hnodup_prev, hn1, fun x hx y hy hxy => hdisj1 x hx (hxy ▸ hy)⟩
    have hu1' : G₀ = (Lprev ++ a₁).toFinset := by
      dsimp only [G₀, a₁]
      rw [hu1, hloop_prev, List.toFinset_append]
    have hdisj2 : ∀ x ∈ Lprev ++ a₁, x ∉ a₂ := fun x hx hxa =>
      hd2 x hxa (hu1'.symm ▸ List.mem_toFinset.mpr hx)
    have hnodup_all : (Lprev ++ a₁ ++ a₂).Nodup :=
      List.nodup_append.mpr ⟨hnodup_1, hn2, fun x hx y hy hxy => hdisj2 x hx (hxy ▸ hy)⟩
    have hu2' : multiRoundAlgLoop f k thresholds samples machines (ℓ + 1) =
        (Lprev ++ a₁ ++ a₂).toFinset := by
      rw [multiRoundAlgLoop_succ, roundStage_eq]
      change thresholdGreedy f k R G₀ τ = (Lprev ++ a₁ ++ a₂).toFinset
      rw [show thresholdGreedy f k R G₀ τ = G₀ ∪ a₂.toFinset from hu2, hu1']
      simp [List.toFinset_append]
    change (Lprev ++ a₁ ++ a₂).Nodup ∧
      multiRoundAlgLoop f k thresholds samples machines (ℓ + 1) = (Lprev ++ a₁ ++ a₂).toFinset ∧
      ∀ (i : ℕ) (hi : i < (Lprev ++ a₁ ++ a₂).length),
        1 ≤ ℓ + 1 →
        τ ≤ marginalGain f ((Lprev ++ a₁ ++ a₂).take i).toFinset (Lprev ++ a₁ ++ a₂)[i]
    refine ⟨hnodup_all, hu2', ?_⟩
    intro i hi _
    rcases lt_or_ge i (Lprev ++ a₁).length with hi1 | hi1
    · rw [List.take_append_of_le_length hi1.le, List.getElem_append_left hi1]
      rcases lt_or_ge i Lprev.length with hi0 | hi0
      · rw [List.take_append_of_le_length hi0.le, List.getElem_append_left hi0]
        have hℓ_pos : 1 ≤ ℓ := by
          by_contra h0
          have hℓ0 : ℓ = 0 := by omega
          subst hℓ0
          simp [Lprev, multiRoundTrace] at hi0
        exact (hanti ℓ (ℓ + 1) hℓ_pos (Nat.le_succ ℓ)).trans (hmarg_prev i hi0 hℓ_pos)
      · have hj : i - Lprev.length < a₁.length := by
          rw [List.length_append] at hi1
          omega
        rw [List.take_append, List.take_of_length_le hi0, List.toFinset_append, ← hloop_prev,
          List.getElem_append_right hi0]
        exact hm1 (i - Lprev.length) hj
    · have hj : i - (Lprev ++ a₁).length < a₂.length := by
        rw [List.length_append] at hi
        omega
      rw [List.take_append, List.take_of_length_le hi1, List.toFinset_append, ← hu1',
        List.getElem_append_right hi1]
      exact hm2 (i - (Lprev ++ a₁).length) hj

/-- Fractional weight `max(0, min(1, x - i))` of the `i`-th element in a fractional prefix of
length `x`. -/
private noncomputable def prefixWeight (i : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (x - (i : ℝ)))

private theorem prefixWeight_mono (i : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    prefixWeight i x ≤ prefixWeight i y :=
  max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right hxy _))

private theorem prefixWeight_eq_one {i : ℕ} {x : ℝ} (h : (i : ℝ) + 1 ≤ x) :
    prefixWeight i x = 1 := by
  unfold prefixWeight
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem prefixWeight_eq_zero {i : ℕ} {x : ℝ} (h : x ≤ (i : ℝ)) :
    prefixWeight i x = 0 := by
  unfold prefixWeight
  have hle : min 1 (x - (i : ℝ)) ≤ 0 := (min_le_right 1 _).trans (by linarith)
  exact max_eq_left hle

private theorem sum_prefixWeight_range (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ (m : ℝ)) :
    ∑ i ∈ Finset.range m, prefixWeight i x = x := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero] at hxm
    simp [le_antisymm hxm hx0]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    rcases le_or_gt x (m : ℝ) with hle | hgt
    · rw [ih hle, prefixWeight_eq_zero hle, add_zero]
    · have hsum_one : ∑ i ∈ Finset.range m, prefixWeight i x = (m : ℝ) := by
        calc ∑ i ∈ Finset.range m, prefixWeight i x
            = ∑ _i ∈ Finset.range m, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i hi => prefixWeight_eq_one ?_
              have hi_le : (i : ℝ) + 1 ≤ (m : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
              linarith
          _ = (m : ℝ) := by simp
      have hlast : prefixWeight m x = x - (m : ℝ) := by
        unfold prefixWeight
        have hle1 : x - (m : ℝ) ≤ 1 := by
          rw [Nat.cast_succ] at hxm
          linarith
        rw [min_eq_right hle1, max_eq_right (by linarith)]
      rw [hsum_one, hlast]
      ring

/-- Piecewise-linear interpolation of the value of the first `x` elements of an ordered list `L`,
matching the fractional prefix valuation in the proof at `main.tex:252`. -/
private noncomputable def prefixValue {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (L : List α) (x : ℝ) : ℝ :=
  f ∅ + ∑ i ∈ Finset.range L.length,
    if h : i < L.length then prefixWeight i x * marginalGain f (L.take i).toFinset L[i] else 0

private theorem prefixValue_mono {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hmono : Monotone f) (L : List α) {x y : ℝ} (hxy : x ≤ y) :
    prefixValue f L x ≤ prefixValue f L y := by
  unfold prefixValue
  gcongr with i hi
  have hlt : i < L.length := Finset.mem_range.mp hi
  simp only [hlt, ↓reduceDIte]
  exact mul_le_mul_of_nonneg_right (prefixWeight_mono i hxy)
    (marginalGain_nonneg_of_monotone hmono _ _)

private theorem prefixValue_nat {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) {L : List α} {m : ℕ} (hm : m ≤ L.length) :
    prefixValue f L (m : ℝ) = f (L.take m).toFinset := by
  induction m with
  | zero =>
    unfold prefixValue
    simp only [Nat.cast_zero, List.take_zero, List.toFinset_nil]
    have hzero : ∑ i ∈ Finset.range L.length,
        (if h : i < L.length then
          prefixWeight i (0 : ℝ) * marginalGain f (L.take i).toFinset L[i]
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hlt : i < L.length := Finset.mem_range.mp hi
      simp only [hlt, ↓reduceDIte, prefixWeight_eq_zero (Nat.cast_nonneg i), zero_mul]
    rw [hzero, add_zero]
  | succ m ih =>
    have hm_lt : m < L.length := hm
    have hdiff : prefixValue f L ((m + 1 : ℕ) : ℝ) - prefixValue f L (m : ℝ) =
        marginalGain f (L.take m).toFinset L[m] := by
      unfold prefixValue
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single m]
      · simp only [hm_lt, ↓reduceDIte]
        rw [prefixWeight_eq_one (by push_cast; linarith),
          prefixWeight_eq_zero le_rfl, one_mul, zero_mul, sub_zero]
      · intro i hi hne
        have hlt : i < L.length := Finset.mem_range.mp hi
        simp only [hlt, ↓reduceDIte]
        rcases lt_or_gt_of_ne hne with hlt_m | hgt_m
        · have hi1 : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt_m
          rw [prefixWeight_eq_one (by push_cast; linarith),
            prefixWeight_eq_one hi1, sub_self]
        · have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt_m
          rw [prefixWeight_eq_zero hm1, prefixWeight_eq_zero (by push_cast at hm1; linarith),
            zero_mul, sub_self]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hm_lt) hnot
    have htake : (L.take (m + 1)).toFinset = insert L[m] (L.take m).toFinset := by
      rw [List.take_succ_eq_append_getElem hm_lt, List.toFinset_append]
      ext x
      simp [or_comm]
    have hmg : marginalGain f (L.take m).toFinset L[m] =
        f (L.take (m + 1)).toFinset - f (L.take m).toFinset := by
      rw [htake]
      rfl
    have hprev := ih hm_lt.le
    linarith

private theorem prefixValue_sub_ge {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (L : List α) {r : ℕ} (hr : r ≤ L.length) {τ : ℝ}
    (hmarg : ∀ (i : ℕ) (hi : i < r),
      τ ≤ marginalGain f (L.take i).toFinset (L[i]'(hi.trans_le hr)))
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbr : b ≤ (r : ℝ)) :
    (b - a) * τ ≤ prefixValue f L b - prefixValue f L a := by
  unfold prefixValue
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hsub_eq : ∑ i ∈ Finset.range L.length,
      ((if h : i < L.length then prefixWeight i b * marginalGain f (L.take i).toFinset L[i]
        else 0) -
       (if h : i < L.length then prefixWeight i a * marginalGain f (L.take i).toFinset L[i]
        else 0)) =
      ∑ i ∈ Finset.range r,
        if hi : i < r then
          (prefixWeight i b - prefixWeight i a) *
            marginalGain f (L.take i).toFinset (L[i]'(hi.trans_le hr))
        else 0 := by
    have hsplit : Finset.range r ⊆ Finset.range L.length := Finset.range_mono hr
    rw [← Finset.sum_subset hsplit]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hil : i < L.length := hir.trans_le hr
      simp only [hil, hir, ↓reduceDIte]
      ring
    · intro i hi hnot
      have hil : i < L.length := Finset.mem_range.mp hi
      have hge : r ≤ i := by
        rw [Finset.mem_range] at hnot
        omega
      have hge' : (r : ℝ) ≤ (i : ℝ) := by exact_mod_cast hge
      simp only [hil, ↓reduceDIte, prefixWeight_eq_zero (hbr.trans hge'),
        prefixWeight_eq_zero ((hab.trans hbr).trans hge'), zero_mul, sub_self]
  rw [hsub_eq]
  calc (b - a) * τ
      = (∑ i ∈ Finset.range r, (prefixWeight i b - prefixWeight i a)) * τ := by
        rw [Finset.sum_sub_distrib, sum_prefixWeight_range r (ha0.trans hab) hbr,
          sum_prefixWeight_range r ha0 (hab.trans hbr)]
    _ = ∑ i ∈ Finset.range r, (prefixWeight i b - prefixWeight i a) * τ := Finset.sum_mul ..
    _ ≤ ∑ i ∈ Finset.range r,
          if hi : i < r then
            (prefixWeight i b - prefixWeight i a) *
              marginalGain f (L.take i).toFinset (L[i]'(hi.trans_le hr))
          else 0 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hir : i < r := Finset.mem_range.mp hi
        simp only [hir, ↓reduceDIte]
        exact mul_le_mul_of_nonneg_left (hmarg i hir)
          (sub_nonneg.mpr (prefixWeight_mono i hab))

private theorem multiRound_step_identity (t : ℕ) (ht : 0 < t) (ℓ : ℕ) :
    (1 - (1 - 1 / ((t : ℝ) + 1)) ^ ℓ) +
      (1 / (t : ℝ)) * (1 - 1 / ((t : ℝ) + 1)) ^ (ℓ + 1) =
      1 - (1 - 1 / ((t : ℝ) + 1)) ^ (ℓ + 1) := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [ht_ne, ht1_ne]
  ring

/-- **Multi-round approximation Lemma** (`main.tex:247-264`):
For any `t ≥ 1`, Algorithm 5 (`multiRoundAlg`) returns a set `G` with `|G| ≤ k` and
`f G ≥ (1 - (1 - 1 / (t + 1))^t) * OPT`. -/
theorem multiRoundAlg_approx {α : Type*} [DecidableEq α] {m : ℕ}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {V : Finset α} {k t : ℕ} (ht : 0 < t)
    {samples : ℕ → List α} {machines : ℕ → Fin m → List α}
    (hcover : ∀ ℓ < t, ∀ e ∈ V, ∃ i : Fin m, e ∈ machines ℓ i) :
    (multiRoundAlg f V k t samples machines).card ≤ k ∧
      (1 - (1 - 1 / ((t : ℝ) + 1)) ^ t) * optVal f V k ≤
        f (multiRoundAlg f V k t samples machines) := by
  rw [multiRoundAlg_eq]
  set OPT := optVal f V k
  set thr := roundThreshold t OPT k
  have hOPT : 0 ≤ OPT := optVal_nonneg hf0 V k
  have hcard_loop : ∀ ℓ, (multiRoundAlgLoop f k thr samples machines ℓ).card ≤ k := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      rw [multiRoundAlgLoop_succ]
      exact card_roundStage_le f _ ih _ _
  refine ⟨hcard_loop t, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hG_empty : multiRoundAlgLoop f 0 thr samples machines t = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard_loop t))
    have hOPT_eq : OPT = f ∅ := by
      apply le_antisymm
      · refine optVal_le fun S _ hS => ?_
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)]
      · exact empty_le_optVal f V 0
    rw [hG_empty, ← hOPT_eq]
    have hbase_nonneg : 0 ≤ 1 - 1 / ((t : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hdiv : 1 / ((t : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by linarith)
      linarith
    have hpow_nonneg : 0 ≤ (1 - 1 / ((t : ℝ) + 1)) ^ t := pow_nonneg hbase_nonneg t
    nlinarith
  · have hanti : ∀ ℓ₁ ℓ₂, 1 ≤ ℓ₁ → ℓ₁ ≤ ℓ₂ → thr ℓ₂ ≤ thr ℓ₁ :=
      fun _ _ _ hℓ => roundThreshold_antitone hOPT k hℓ
    have hspec := multiRoundTrace_spec f k thr samples machines hanti
    set Lt := multiRoundTrace f k thr samples machines t
    obtain ⟨hLt_nodup, hLt_eq, _⟩ := hspec t
    have hLt_len : Lt.length ≤ k := by
      have hlen_card : Lt.length = Lt.toFinset.card := (List.toFinset_card_of_nodup hLt_nodup).symm
      rw [hlen_card, ← hLt_eq]
      exact hcard_loop t
    have hind : ∀ ℓ ≤ t,
        (1 - (1 - 1 / ((t : ℝ) + 1)) ^ ℓ) * OPT ≤
          prefixValue f Lt (((ℓ : ℝ) / (t : ℝ)) * (k : ℝ)) := by
      intro ℓ hℓt
      induction ℓ with
      | zero =>
        simp only [pow_zero, sub_self, zero_mul, Nat.cast_zero, zero_div]
        have h0 : prefixValue f Lt (0 : ℝ) = f ∅ := by
          simpa using prefixValue_nat f (L := Lt) (m := 0) (Nat.zero_le Lt.length)
        rw [h0]
        exact hf0
      | succ ℓ ih =>
        have hprev := ih (Nat.le_of_succ_le hℓt)
        set Lℓ := multiRoundTrace f k thr samples machines (ℓ + 1)
        obtain ⟨hLℓ_nodup, hLℓ_eq, hLℓ_marg⟩ := hspec (ℓ + 1)
        have hpref : Lℓ <+: Lt := multiRoundTrace_prefix f k thr samples machines hℓt
        have hLℓ_len_le : Lℓ.length ≤ Lt.length := hpref.length_le
        have htake_eq : ∀ i ≤ Lℓ.length, Lt.take i = Lℓ.take i := fun i hi => by
          obtain ⟨suf, hsuf⟩ := hpref
          rw [← hsuf, List.take_append_of_le_length hi]
        have hget_eq : ∀ (i : ℕ) (hi : i < Lℓ.length),
            (Lt[i]'(hi.trans_le hLℓ_len_le)) = Lℓ[i] := fun i hi => by
          obtain ⟨suf, hsuf⟩ := hpref
          simp only [← hsuf, List.getElem_append_left hi]
        rcases le_or_gt ((((ℓ + 1 : ℕ) : ℝ) / (t : ℝ)) * (k : ℝ)) (Lℓ.length : ℝ) with hcase | hcase
        · have ha0 : 0 ≤ ((ℓ : ℝ) / (t : ℝ)) * (k : ℝ) := by positivity
          have hab : ((ℓ : ℝ) / (t : ℝ)) * (k : ℝ) ≤
              ((((ℓ + 1 : ℕ) : ℝ) / (t : ℝ)) * (k : ℝ)) := by
            gcongr
            exact_mod_cast Nat.le_succ ℓ
          have hmarg_Lt : ∀ (i : ℕ) (hi : i < Lℓ.length),
              thr (ℓ + 1) ≤
                marginalGain f (Lt.take i).toFinset (Lt[i]'(hi.trans_le hLℓ_len_le)) := by
            intro i hi
            rw [htake_eq i hi.le, hget_eq i hi]
            exact hLℓ_marg i hi (Nat.succ_pos ℓ)
          have hgain := prefixValue_sub_ge f Lt hLℓ_len_le hmarg_Lt ha0 hab hcase
          have hdiff_x : ((((ℓ + 1 : ℕ) : ℝ) / (t : ℝ)) * (k : ℝ) -
              ((ℓ : ℝ) / (t : ℝ)) * (k : ℝ)) * thr (ℓ + 1) =
              (1 / (t : ℝ)) * (1 - 1 / ((t : ℝ) + 1)) ^ (ℓ + 1) * OPT := by
            dsimp only [thr]
            rw [roundThreshold_eq]
            have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
            push_cast
            field_simp [ht_ne, hk_ne]
            ring
          have hid := congrArg (· * OPT) (multiRound_step_identity t ht ℓ)
          linarith
        · have hfrac_le : ((((ℓ + 1 : ℕ) : ℝ) / (t : ℝ)) * (k : ℝ)) ≤ (k : ℝ) := by
            have h1 : (((ℓ + 1 : ℕ) : ℝ) / (t : ℝ)) ≤ 1 :=
              (div_le_one (Nat.cast_pos.mpr ht)).mpr (by exact_mod_cast hℓt)
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
          have hcard_lt : (multiRoundAlgLoop f k thr samples machines (ℓ + 1)).card < k := by
            have hlen_card : Lℓ.length = Lℓ.toFinset.card :=
              (List.toFinset_card_of_nodup hLℓ_nodup).symm
            rw [hLℓ_eq, ← hlen_card]
            have hlt_real : (Lℓ.length : ℝ) < (k : ℝ) := hcase.trans_le hfrac_le
            exact_mod_cast hlt_real
          obtain ⟨O, hOV, hOk, hOf⟩ := exists_optSet f V k
          set Gℓ := multiRoundAlgLoop f k thr samples machines (ℓ + 1)
          have hGℓ_stage : Gℓ = roundStage f k (thr (ℓ + 1))
              (multiRoundAlgLoop f k thr samples machines ℓ) (samples ℓ) (machines ℓ) :=
            multiRoundAlgLoop_succ f k thr samples machines ℓ
          have hsubm : f O - f Gℓ ≤ ∑ e ∈ O \ Gℓ, marginalGain f Gℓ e :=
            hf.sub_le_sum_marginalGain_of_monotone hmono Gℓ O
          have hsum_le : ∑ e ∈ O \ Gℓ, marginalGain f Gℓ e ≤ ((O \ Gℓ).card : ℝ) * thr (ℓ + 1) := by
            calc ∑ e ∈ O \ Gℓ, marginalGain f Gℓ e
                ≤ ∑ _e ∈ O \ Gℓ, thr (ℓ + 1) := by
                  refine Finset.sum_le_sum fun e he => ?_
                  obtain ⟨heO, heG⟩ := Finset.mem_sdiff.mp he
                  rw [hGℓ_stage] at heG hcard_lt ⊢
                  exact (marginalGain_lt_of_roundStage_card_lt hf (hcover ℓ (Nat.lt_of_succ_le hℓt))
                    hcard_lt (hOV heO) heG).le
              _ = ((O \ Gℓ).card : ℝ) * thr (ℓ + 1) := by simp
          have hthr_nonneg : 0 ≤ thr (ℓ + 1) := by
            dsimp only [thr]
            rw [roundThreshold_eq]
            have h1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
            have hdiv : 1 / ((t : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by linarith)
            exact mul_nonneg (pow_nonneg (by linarith) _) (div_nonneg hOPT (Nat.cast_nonneg k))
          have hcard_sdiff : ((O \ Gℓ).card : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hOk
          have hkt : (k : ℝ) * thr (ℓ + 1) = (1 - 1 / ((t : ℝ) + 1)) ^ (ℓ + 1) * OPT := by
            dsimp only [thr]
            rw [roundThreshold_eq]
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
            field_simp [hk_ne]
          have hval_Gℓ : (1 - (1 - 1 / ((t : ℝ) + 1)) ^ (ℓ + 1)) * OPT ≤ f Gℓ := by
            have hmul : ((O \ Gℓ).card : ℝ) * thr (ℓ + 1) ≤ (k : ℝ) * thr (ℓ + 1) :=
              mul_le_mul_of_nonneg_right hcard_sdiff hthr_nonneg
            linarith
          have hpref_Gℓ : prefixValue f Lt (Lℓ.length : ℝ) = f Gℓ := by
            rw [prefixValue_nat f hLℓ_len_le, htake_eq Lℓ.length le_rfl,
              List.take_length, ← hLℓ_eq]
          exact hval_Gℓ.trans (hpref_Gℓ ▸ prefixValue_mono hmono Lt hcase.le)
    have hfinal := hind t le_rfl
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    have harg : ((t : ℝ) / (t : ℝ)) * (k : ℝ) = (k : ℝ) := by
      rw [div_self ht_ne, one_mul]
    rw [harg] at hfinal
    have hval_eq : prefixValue f Lt (k : ℝ) =
        f (multiRoundAlgLoop f k thr samples machines t) := by
      have hlen_le_k : (Lt.length : ℝ) ≤ (k : ℝ) := by exact_mod_cast hLt_len
      have hge : prefixValue f Lt (k : ℝ) = prefixValue f Lt (Lt.length : ℝ) := by
        unfold prefixValue
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < Lt.length := Finset.mem_range.mp hi
        simp only [hlt, ↓reduceDIte]
        have hi1 : (i : ℝ) + 1 ≤ (Lt.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [prefixWeight_eq_one (hi1.trans hlen_le_k), prefixWeight_eq_one hi1]
      rw [hge, prefixValue_nat f le_rfl, List.take_length, ← hLt_eq]
    exact hval_eq ▸ hfinal

/-- The `2t`-round approximation factor `1 - (1 - 1 / (t + 1))^t` converges to `1 - 1 / e`
as `t → ∞` (`main.tex:240`). -/
theorem multiRoundFactor_tendsto :
    Tendsto (fun t : ℕ => 1 - (1 - 1 / ((t : ℝ) + 1)) ^ t) atTop (𝓝 (1 - Real.exp (-1))) := by
  have h1 : Tendsto (fun t : ℕ => (1 + (1 : ℝ) / (t : ℝ)) ^ t) atTop (𝓝 (Real.exp 1)) :=
    Real.tendsto_one_add_div_pow_exp (1 : ℝ)
  have hinv : Tendsto (fun t : ℕ => ((1 + (1 : ℝ) / (t : ℝ)) ^ t)⁻¹) atTop
      (𝓝 (Real.exp 1)⁻¹) :=
    h1.inv₀ (Real.exp_pos 1).ne'
  have heq : ∀ᶠ t : ℕ in atTop,
      ((1 + (1 : ℝ) / (t : ℝ)) ^ t)⁻¹ = (1 - 1 / ((t : ℝ) + 1)) ^ t := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
    rw [← inv_pow]
    congr 1
    field_simp [ht_ne, ht1_ne]
    ring
  have hpow : Tendsto (fun t : ℕ => (1 - 1 / ((t : ℝ) + 1)) ^ t) atTop (𝓝 (Real.exp (-1))) := by
    rw [Real.exp_neg]
    exact hinv.congr' heq
  exact tendsto_const_nhds.sub hpow

end Papers.arxiv_1810_01489
