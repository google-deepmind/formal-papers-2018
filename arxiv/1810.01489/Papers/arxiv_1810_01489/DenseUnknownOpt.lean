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
public import Papers.arxiv_1810_01489.Algorithms
public import Papers.arxiv_1810_01489.MemoryAnalysis
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1810_01489.Approximation

/-!
# Removing Knowledge of `OPT`: Dense 2-Round Algorithm (Appendix A.1)

This module formalizes the dense/sparse classification, geometric threshold schedule, and
Algorithm 6 (dense inputs) from Appendix A of Liu and Vondrak, *Submodular Optimization in the
MapReduce Model* (`arXiv:1810.01489`):

1. **Dense / sparse classification (`main.tex:226, 232`)**: an input is dense if at least
   `√(nk)` elements satisfy `f({e}) ≥ OPT / (2k)`, and sparse otherwise.
2. **Algorithm 6 (`alg:one-half-two-round-dense-class`, `main.tex:347-376`)**: 2-round
   `(1/2 - ε)`-approximation for dense inputs, trying `L = ⌈log₂ k / ε⌉` geometric thresholds
   `τ_j = v (1 + ε)^j / k` built from `v = max_{e ∈ S} f({e})`.
3. **Lemma `lem:close-guess` (`main.tex:378-384`)**: deterministic and high-probability
   (`1 - exp (-4k)`) `(1/2 - ε)`-approximation guarantees for Algorithm 6 on dense inputs.
4. **Dense memory Lemma (`main.tex:386-391`)**: stopping-time analysis proving that total
   filtered elements sent to `C` across all `L` thresholds is at most `3 L √(nk)` with
   probability at least `1 - exp (-4k) - L exp (-(2 - log 2) k)`.

## Main definitions

* `Papers.arxiv_1810_01489.largeElems`, `Papers.arxiv_1810_01489.IsDenseInput`,
  `Papers.arxiv_1810_01489.IsSparseInput`: classification into dense and sparse inputs.
* `Papers.arxiv_1810_01489.numGuesses`, `Papers.arxiv_1810_01489.guessThreshold`:
  geometric threshold schedule `τ_j = v (1 + ε)^j / k`, `j = 1, …, ⌈log₂ k / ε⌉`.
* `Papers.arxiv_1810_01489.denseTwoRoundAlg`, `Papers.arxiv_1810_01489.denseTwoRoundSentCard`:
  Algorithm 6 (`alg:one-half-two-round-dense-class`, `main.tex:347-376`).

## Main results

* `Papers.arxiv_1810_01489.denseTwoRoundAlg_approx_of_v_bounds`: deterministic `(1/2 - ε)`
  approximation when `OPT / (2k) ≤ v ≤ OPT`.
* `Papers.arxiv_1810_01489.denseTwoRoundAlg_approx_prob`: Lemma `lem:close-guess`
  (`main.tex:378-384`).
* `Papers.arxiv_1810_01489.denseTwoRoundAlg_memory_prob`: Lemma at `main.tex:386-391`.

## References

* Paul Liu and Jan Vondrak, *Submodular Optimization in the MapReduce Model*, SOSA 2019 /
  `arXiv:1810.01489`, Appendix A.
-/

public section

namespace Papers.arxiv_1810_01489

open Cslib.Algorithms.Lean.Submodular Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ## Dense / sparse classification and threshold guessing schedule -/

/-- Elements `e ∈ V` with singleton value `f({e}) ≥ OPT / (2k)` (`main.tex:226, 232`). -/
noncomputable def largeElems {α : Type*} (f : Finset α → ℝ) (V : Finset α) (k : ℕ) : Finset α :=
  V.filter (fun e => @decide (optVal f V k / (2 * (k : ℝ)) ≤ f {e}) (Classical.dec _))

theorem mem_largeElems {α : Type*} {f : Finset α → ℝ} {V : Finset α} {k : ℕ} {e : α} :
    e ∈ largeElems f V k ↔ e ∈ V ∧ optVal f V k / (2 * (k : ℝ)) ≤ f {e} := by
  unfold largeElems
  simp

/-- An input is **dense** if at least `√(nk)` elements have `f({e}) ≥ OPT / (2k)`
(`main.tex:226`). -/
def IsDenseInput {α : Type*} (f : Finset α → ℝ) (V : Finset α) (k : ℕ) : Prop :=
  Real.sqrt ((V.card : ℝ) * (k : ℝ)) ≤ ((largeElems f V k).card : ℝ)

theorem IsDenseInput.le_card {α : Type*} {f : Finset α → ℝ} {V : Finset α} {k : ℕ}
    (h : IsDenseInput f V k) :
    Real.sqrt ((V.card : ℝ) * (k : ℝ)) ≤ ((largeElems f V k).card : ℝ) := h

theorem isDenseInput_iff {α : Type*} {f : Finset α → ℝ} {V : Finset α} {k : ℕ} :
    IsDenseInput f V k ↔ Real.sqrt ((V.card : ℝ) * (k : ℝ)) ≤ ((largeElems f V k).card : ℝ) :=
  Iff.rfl

/-- An input is **sparse** if at most `√(nk)` elements have `f({e}) ≥ OPT / (2k)`
(`main.tex:226`). -/
def IsSparseInput {α : Type*} (f : Finset α → ℝ) (V : Finset α) (k : ℕ) : Prop :=
  ((largeElems f V k).card : ℝ) ≤ Real.sqrt ((V.card : ℝ) * (k : ℝ))

theorem IsSparseInput.card_le {α : Type*} {f : Finset α → ℝ} {V : Finset α} {k : ℕ}
    (h : IsSparseInput f V k) :
    ((largeElems f V k).card : ℝ) ≤ Real.sqrt ((V.card : ℝ) * (k : ℝ)) := h

theorem isSparseInput_iff {α : Type*} {f : Finset α → ℝ} {V : Finset α} {k : ℕ} :
    IsSparseInput f V k ↔ ((largeElems f V k).card : ℝ) ≤ Real.sqrt ((V.card : ℝ) * (k : ℝ)) :=
  Iff.rfl

theorem isDenseInput_or_isSparseInput {α : Type*} (f : Finset α → ℝ) (V : Finset α) (k : ℕ) :
    IsDenseInput f V k ∨ IsSparseInput f V k :=
  le_total _ _

/-- Number of geometric threshold guesses `⌈(1 / ε) log₂ k⌉` (`main.tex:356, 408`). -/
noncomputable def numGuesses (k : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (k : ℝ) / ε)

/-- The `j`-th guessed threshold `τ_j = v (1 + ε)^j / k` (`main.tex:357, 409`). -/
noncomputable def guessThreshold (v : ℝ) (k : ℕ) (ε : ℝ) (j : ℕ) : ℝ :=
  v * (1 + ε) ^ j / (k : ℝ)

theorem guessThreshold_nonneg {v : ℝ} (hv : 0 ≤ v) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (j : ℕ) :
    0 ≤ guessThreshold v k ε j := by
  unfold guessThreshold
  positivity

/-- Best solution (maximizing `f`) from a list of candidate sets (`main.tex:373, 412`). -/
noncomputable def bestOfList {α : Type*} (f : Finset α → ℝ) : List (Finset α) → Finset α
  | [] => ∅
  | [G] => G
  | G :: rest =>
    let best := bestOfList f rest
    @ite _ (f best ≤ f G) (Classical.dec _) G best

/-- Maximum singleton value `max_{e ∈ S} f({e})` (returning `0` when `S = []`). -/
noncomputable def maxSingletonVal {α : Type*} (f : Finset α → ℝ) (S : List α) : ℝ :=
  S.foldl (fun acc e => max acc (f {e})) 0

theorem le_bestOfList {α : Type*} (f : Finset α → ℝ) {L : List (Finset α)} {G : Finset α}
    (hG : G ∈ L) : f G ≤ f (bestOfList f L) := by
  induction L with
  | nil => cases hG
  | cons H rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hG
      subst hG
      rfl
    | cons H2 rest2 =>
      unfold bestOfList
      dsimp only
      rcases List.mem_cons.mp hG with rfl | hmem
      · by_cases h : f (bestOfList f (H2 :: rest2)) ≤ f G
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; linarith
      · have hle := ih hmem
        by_cases h : f (bestOfList f (H2 :: rest2)) ≤ f H
        · rw [ite_eq_left h]; exact hle.trans h
        · rw [ite_eq_right h]; exact hle

theorem card_bestOfList_le {α : Type*} (f : Finset α → ℝ) {k : ℕ}
    {L : List (Finset α)} (hL : ∀ G ∈ L, G.card ≤ k) :
    (bestOfList f L).card ≤ k := by
  induction L with
  | nil => simp [bestOfList]
  | cons H rest ih =>
    cases rest with
    | nil => exact hL H (List.mem_singleton_self H)
    | cons H2 rest2 =>
      unfold bestOfList
      dsimp only
      by_cases h : f (bestOfList f (H2 :: rest2)) ≤ f H
      · rw [ite_eq_left h]; exact hL H (List.mem_cons_self ..)
      · rw [ite_eq_right h]; exact ih fun G hG => hL G (List.mem_cons_of_mem H hG)

theorem maxSingletonVal_nonneg {α : Type*} (f : Finset α → ℝ) (S : List α) :
    0 ≤ maxSingletonVal f S := by
  have hgen : ∀ (L : List α) (a : ℝ), a ≤ L.foldl (fun acc e => max acc (f {e})) a := by
    intro L
    induction L with
    | nil => intro _; exact le_rfl
    | cons e rest ih => intro a; rw [List.foldl_cons]; exact (le_max_left a (f {e})).trans (ih _)
  exact hgen S 0

theorem le_maxSingletonVal {α : Type*} (f : Finset α → ℝ) {S : List α} {e : α}
    (he : e ∈ S) : f {e} ≤ maxSingletonVal f S := by
  have hinit : ∀ (L : List α) (a : ℝ), a ≤ L.foldl (fun acc x => max acc (f {x})) a := by
    intro L
    induction L with
    | nil => intro _; exact le_rfl
    | cons x rest ih => intro a; rw [List.foldl_cons]; exact (le_max_left a (f {x})).trans (ih _)
  have hgen : ∀ (L : List α) (a : ℝ), e ∈ L → f {e} ≤ L.foldl (fun acc x => max acc (f {x})) a := by
    intro L
    induction L with
    | nil => intro _ h; cases h
    | cons x rest ih =>
      intro a hx
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact (le_max_right a (f {e})).trans (hinit rest _)
      · exact ih _ hrest
  exact hgen S 0 he

theorem maxSingletonVal_le {α : Type*} (f : Finset α → ℝ) {S : List α} {c : ℝ}
    (hc : 0 ≤ c) (hS : ∀ e ∈ S, f {e} ≤ c) : maxSingletonVal f S ≤ c := by
  have hgen : ∀ (L : List α) (a : ℝ), a ≤ c → (∀ e ∈ L, f {e} ≤ c) →
      L.foldl (fun acc x => max acc (f {x})) a ≤ c := by
    intro L
    induction L with
    | nil => intro _ ha _; exact ha
    | cons x rest ih =>
      intro a ha hx
      rw [List.foldl_cons]
      exact ih (max a (f {x})) (max_le ha (hx x (List.mem_cons_self ..)))
        (fun y hy => hx y (List.mem_cons_of_mem x hy))
  exact hgen S 0 hc hS

theorem exists_eq_maxSingletonVal {α : Type*} (f : Finset α → ℝ) {S : List α}
    (hpos : 0 < maxSingletonVal f S) : ∃ e ∈ S, f {e} = maxSingletonVal f S := by
  have hgen : ∀ (L : List α) (a : ℝ),
      L.foldl (fun acc x => max acc (f {x})) a = a ∨
        ∃ e ∈ L, f {e} = L.foldl (fun acc x => max acc (f {x})) a := by
    intro L
    induction L with
    | nil => intro a; exact Or.inl rfl
    | cons x rest ih =>
      intro a
      rw [List.foldl_cons]
      rcases ih (max a (f {x})) with heq | ⟨e, he, hval⟩
      · rcases le_total a (f {x}) with h | h
        · right; refine ⟨x, List.mem_cons_self .., ?_⟩; rw [heq, max_eq_right h]
        · left; rw [heq, max_eq_left h]
      · right; exact ⟨e, List.mem_cons_of_mem x he, hval⟩
  rcases hgen S 0 with h0 | ⟨e, he, hval⟩
  · exfalso; unfold maxSingletonVal at hpos; linarith
  · exact ⟨e, he, hval⟩

private theorem maxSingletonVal_cons_of_sorted {α : Type*} {f : Finset α → ℝ}
    {e : α} {rest : List α} (he0 : 0 ≤ f {e}) (hsorted : ∀ x ∈ rest, f {x} ≤ f {e}) :
    maxSingletonVal f (e :: rest) = f {e} := by
  apply le_antisymm
  · refine maxSingletonVal_le f he0 fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact le_rfl
    · exact hsorted x hrest
  · exact le_maxSingletonVal f (List.mem_cons_self ..)

private theorem numGuesses_pos {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ numGuesses k ε := by
  unfold numGuesses
  have hlog : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_one]
    exact_mod_cast hk
  have hdiv : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) / ε := (one_le_div hε0).mpr (hε1.trans hlog)
  exact Nat.one_le_iff_ne_zero.mpr (fun h0 => by
    have hle := Nat.le_ceil (Real.logb 2 (k : ℝ) / ε)
    rw [h0, Nat.cast_zero] at hle
    linarith)

private theorem one_add_pow_numGuesses_ge {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (k : ℝ) ≤ (1 + ε) ^ numGuesses k ε := by
  have hconc := strictConcaveOn_log_Ioi.concaveOn
  have hlog_step : ε * Real.log 2 ≤ Real.log (1 + ε) := by
    have h := hconc.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2)) (sub_nonneg.mpr hε1) hε0.le
      (sub_add_cancel 1 ε)
    simp only [smul_eq_mul, mul_one, Real.log_one, mul_zero, zero_add] at h
    have heq : 1 - ε + ε * 2 = 1 + ε := by ring
    rwa [heq] at h
  have hceil : Real.logb 2 (k : ℝ) / ε ≤ (numGuesses k ε : ℝ) := Nat.le_ceil _
  have hlog_k_le : Real.log (k : ℝ) ≤ (numGuesses k ε : ℝ) * Real.log (1 + ε) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hprod : Real.log (k : ℝ) = (Real.logb 2 (k : ℝ) / ε) * (ε * Real.log 2) := by
      rw [Real.logb]; field_simp [hε0.ne', hlog2_pos.ne']
    rw [hprod]
    calc (Real.logb 2 (k : ℝ) / ε) * (ε * Real.log 2)
        ≤ (numGuesses k ε : ℝ) * (ε * Real.log 2) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ ≤ (numGuesses k ε : ℝ) * Real.log (1 + ε) :=
          mul_le_mul_of_nonneg_left hlog_step (Nat.cast_nonneg _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (1 + ε) ^ numGuesses k ε := by positivity
  rw [← Real.log_pow] at hlog_k_le
  exact (Real.log_le_log_iff hk_pos hpow_pos).mp hlog_k_le

/-- Unified deterministic `(1/2 - ε)`-approximation lemma shared by Algorithms 6 and 7:
whenever `OPT / (2k) ≤ v` and candidate `sols j` achieves the threshold guarantee at
`τ_j = v (1 + ε)^j / k` for `j = 1, …, L = numGuesses k ε`, the best candidate achieves
`(1/2 - ε) OPT`. -/
theorem approx_of_guess_family {α : Type*}
    {f : Finset α → ℝ} (hmono : Monotone f) (hf0 : f ∅ = 0)
    {V : Finset α} {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {v : ℝ} (hv_lo : optVal f V k / (2 * (k : ℝ)) ≤ v)
    (sols : ℕ → Finset α)
    (hcard : ∀ j, 1 ≤ j → j ≤ numGuesses k ε → (sols j).card ≤ k)
    (hbelow : ∀ j, 1 ≤ j → j ≤ numGuesses k ε →
      guessThreshold v k ε j ≤ optVal f V k / (2 * (k : ℝ)) →
      min ((k : ℝ) * guessThreshold v k ε j) (optVal f V k / 2) ≤ f (sols j))
    (hatv : ∀ j, 1 ≤ j → j ≤ numGuesses k ε →
      0 < optVal f V k → guessThreshold v k ε j ≤ v →
      guessThreshold v k ε j ≤ f (sols j)) :
    let best := bestOfList f ((List.range (numGuesses k ε)).map (fun idx => sols (idx + 1)))
    best.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f best := by
  set L := numGuesses k ε
  set OPT := optVal f V k
  set cands := (List.range L).map (fun idx => sols (idx + 1))
  have hL_pos : 1 ≤ L := numGuesses_pos hk hε0 hε1
  have hbest_card : (bestOfList f cands).card ≤ k := by
    refine card_bestOfList_le f fun G hG => ?_
    rw [List.mem_map] at hG
    obtain ⟨idx, hidx, rfl⟩ := hG
    exact hcard (idx + 1) (Nat.succ_pos idx) (List.mem_range.mp hidx)
  refine ⟨hbest_card, ?_⟩
  have hOPT_nn : 0 ≤ OPT := optVal_nonneg hf0.ge V k
  rcases hOPT_nn.eq_or_lt with hOPT0 | hOPT_pos
  · rw [← hOPT0, mul_zero]
    exact hf0.ge.trans (hmono (Finset.empty_subset _))
  · have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_lo
    have hτ_step : ∀ j, guessThreshold v k ε (j + 1) = (1 + ε) * guessThreshold v k ε j := by
      intro j; unfold guessThreshold; rw [pow_succ]; ring
    have hτ_L : v ≤ guessThreshold v k ε L := by
      unfold guessThreshold
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      rw [le_div_iff₀ hk_pos]
      exact mul_le_mul_of_nonneg_left (one_add_pow_numGuesses_ge hk hε0 hε1) hv_pos.le
    have hτ_1_le_v : guessThreshold v k ε 1 ≤ v := by
      unfold guessThreshold
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      rw [pow_one, div_le_iff₀ hk_pos]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hmem_cands : ∀ j, 1 ≤ j → j ≤ L → sols j ∈ cands := by
      intro j hj1 hjL
      rw [List.mem_map]
      exact ⟨j - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
    have hex_close : ∀ target : ℝ,
        guessThreshold v k ε 1 ≤ target → target ≤ guessThreshold v k ε L →
        ∃ j, 1 ≤ j ∧ j ≤ L ∧ target / (1 + ε) ≤ guessThreshold v k ε j ∧
          guessThreshold v k ε j ≤ target := by
      intro target hlo hhi
      set Sfilt := (Finset.Icc 1 L).filter (fun j =>
          @decide (guessThreshold v k ε j ≤ target) (Classical.dec _))
      have hne : Sfilt.Nonempty :=
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hL_pos⟩, by simpa using hlo⟩⟩
      set j := Sfilt.max' hne
      have hj_mem : j ∈ Sfilt := Finset.max'_mem Sfilt hne
      simp only [Sfilt, Finset.mem_filter, Finset.mem_Icc, decide_eq_true_eq] at hj_mem
      refine ⟨j, hj_mem.1.1, hj_mem.1.2, ?_, hj_mem.2⟩
      rcases hj_mem.1.2.eq_or_lt with hjL | hj_lt
      · rw [hjL]
        have h1 : target / (1 + ε) ≤ target :=
          div_le_self
            (by linarith [show 0 ≤ guessThreshold v k ε 1 by unfold guessThreshold; positivity])
            (by linarith)
        exact h1.trans hhi
      · have hgt : target < guessThreshold v k ε (j + 1) := by
          by_contra hle; push Not at hle
          have hmem' : j + 1 ∈ Sfilt :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj_lt⟩, by simpa using hle⟩
          have hmax : j + 1 ≤ j := Finset.le_max' Sfilt (j + 1) hmem'
          omega
        rw [hτ_step j] at hgt
        exact ((div_lt_iff₀' (by linarith : (0 : ℝ) < 1 + ε)).mpr hgt).le
    rcases le_or_gt (guessThreshold v k ε 1) (OPT / (2 * (k : ℝ))) with hcase1 | hcase2
    · obtain ⟨j, hj1, hjL, hlo, hhi⟩ := hex_close (OPT / (2 * (k : ℝ))) hcase1 (hv_lo.trans hτ_L)
      have hsol := hbelow j hj1 hjL hhi
      have h1 : (1 / 2 - ε) * OPT ≤ (k : ℝ) * guessThreshold v k ε j := by
        have hmul := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg k)
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsimp : (k : ℝ) * (OPT / (2 * (k : ℝ)) / (1 + ε)) = OPT / (2 * (1 + ε)) := by
          field_simp [hk_ne]
        rw [hsimp] at hmul
        have hrat : (1 / 2 - ε) * OPT ≤ OPT / (2 * (1 + ε)) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + ε))]
          nlinarith [sq_nonneg ε]
        exact hrat.trans hmul
      have h2 : (1 / 2 - ε) * OPT ≤ OPT / 2 := by nlinarith
      exact (le_min h1 h2).trans (hsol.trans (le_bestOfList f (hmem_cands j hj1 hjL)))
    · obtain ⟨j, hj1, hjL, hlo, hhi⟩ := hex_close v hτ_1_le_v hτ_L
      have hsol := hatv j hj1 hjL hOPT_pos hhi
      have hv_big : OPT / (2 * (1 + ε)) < v := by
        unfold guessThreshold at hcase2
        rw [pow_one] at hcase2
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have h1 : OPT / 2 < v * (1 + ε) := by
          have := mul_lt_mul_of_pos_left hcase2 hk_pos
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          field_simp [hk_ne] at this
          linarith
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + ε))]
        linarith
      have hrat : (1 / 2 - ε) * OPT ≤ OPT / (2 * (1 + ε) ^ 2) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + ε) ^ 2)]
        have hpoly : (1 / 2 - ε) * (2 * (1 + ε) ^ 2) = 1 - 3 * ε ^ 2 - 2 * ε ^ 3 := by ring
        have hle1 : 1 - 3 * ε ^ 2 - 2 * ε ^ 3 ≤ 1 := by
          have : 0 ≤ 3 * ε ^ 2 + 2 * ε ^ 3 := by positivity
          linarith
        nlinarith
      have hstep : OPT / (2 * (1 + ε) ^ 2) ≤ v / (1 + ε) := by
        have h1 := (div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 + ε)).mpr hv_big.le
        refine (le_of_eq ?_).trans h1
        have hne : (1 + ε) ≠ 0 := by linarith
        field_simp [hne]
      exact (hrat.trans (hstep.trans (hlo.trans hsol))).trans
        (le_bestOfList f (hmem_cands j hj1 hjL))

/-! ## Algorithm 6: 2-round `(1/2 - ε)`-approximation for dense inputs -/

/-- **Algorithm 6** (`main.tex:347-376`, Algorithm `alg:one-half-two-round-dense-class`):
Computes `v = max_{e ∈ S} f({e})` from the shared random sample `S`, runs Algorithm 4 in
parallel for `τ_j = v (1 + ε)^j / k` (`j = 1, …, ⌈log₂ k / ε⌉`), and returns the best solution. -/
noncomputable def denseTwoRoundAlg {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (sample : List α) (machines : Fin m → List α) : Finset α :=
  let v := maxSingletonVal f sample
  let L := numGuesses k ε
  bestOfList f ((List.range L).map fun idx =>
    twoRoundWithGuess f k (guessThreshold v k ε (idx + 1)) sample machines)

theorem card_denseTwoRoundAlg_le {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (ε : ℝ) (sample : List α) (machines : Fin m → List α) :
    (denseTwoRoundAlg f k ε sample machines).card ≤ k := by
  unfold denseTwoRoundAlg
  refine card_bestOfList_le f fun G hG => ?_
  rw [List.mem_map] at hG
  obtain ⟨_, _, rfl⟩ := hG
  rw [twoRoundWithGuess_eq]
  exact card_roundStage_le f _ (by simp) _ _

/-- Total number of filtered elements sent across all `L = numGuesses k ε` thresholds to `C`
in Algorithm 6 (`main.tex:386-391`). -/
noncomputable def denseTwoRoundSentCard {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Finset α → ℝ) (k : ℕ) (ε : ℝ)
    (sample : List α) (machines : Fin m → List α) : ℕ :=
  let v := maxSingletonVal f sample
  ∑ idx : Fin (numGuesses k ε),
    (roundStageCentralInput f k (guessThreshold v k ε (idx.1 + 1)) ∅ sample machines).length

/-- Deterministic guarantee for Algorithm 6: whenever the shared sample `S` contains an element
with `f({e}) ≥ OPT / (2k)` (so `OPT / (2k) ≤ v`), Algorithm 6 returns a `(1/2 - ε)`
approximation. -/
theorem denseTwoRoundAlg_approx_of_v_bounds {α : Type*} [DecidableEq α] {m : ℕ}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : f ∅ = 0)
    {V : Finset α} {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {sample : List α} {machines : Fin m → List α}
    (hcover : ∀ e ∈ V, ∃ i : Fin m, e ∈ machines i)
    (hv_lo : optVal f V k / (2 * (k : ℝ)) ≤ maxSingletonVal f sample) :
    (denseTwoRoundAlg f k ε sample machines).card ≤ k ∧
      (1 / 2 - ε) * optVal f V k ≤ f (denseTwoRoundAlg f k ε sample machines) := by
  set v := maxSingletonVal f sample
  have hOPT_nn : 0 ≤ optVal f V k := optVal_nonneg hf0.ge V k
  refine approx_of_guess_family hmono hf0 hk hε0 hε1 hv_lo
    (fun j => twoRoundWithGuess f k (guessThreshold v k ε j) sample machines) ?_ ?_ ?_
  · intro j _ _
    rw [twoRoundWithGuess_eq]
    exact card_roundStage_le f _ (by simp) sample machines
  · intro j _ _ hle
    have hv_nn : 0 ≤ v := (div_nonneg hOPT_nn (by positivity)).trans hv_lo
    have hτ_nn : 0 ≤ guessThreshold v k ε j := by unfold guessThreshold; positivity
    have hgen := twoRoundWithGuess_approx_general (k := k) (sample := sample) hf hmono hf0.ge
      hτ_nn hcover
    refine (min_le_min_left _ ?_).trans hgen
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkt : (k : ℝ) * guessThreshold v k ε j ≤ optVal f V k / 2 := by
      have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)
      refine this.trans_eq ?_
      field_simp [hk_ne]
    linarith
  · intro j _ _ hOPT_pos hτ_le_v
    have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_lo
    obtain ⟨e, heS, hfe⟩ := exists_eq_maxSingletonVal f hv_pos
    set G₀ := thresholdGreedy f k sample ∅ (guessThreshold v k ε j)
    have hG0_ne : G₀ ≠ ∅ := by
      intro hEmpty
      have hcard_lt : G₀.card < k := by rw [hEmpty, Finset.card_empty]; omega
      have hnot : e ∉ G₀ := by rw [hEmpty]; exact Finset.notMem_empty e
      have hlt : marginalGain f G₀ e < guessThreshold v k ε j :=
        marginalGain_lt_of_notMem_thresholdGreedy hf sample ∅ (guessThreshold v k ε j)
          hcard_lt heS hnot
      rw [hEmpty, marginalGain_empty_of_map_empty hf0, hfe] at hlt
      linarith
    have hG0_card : 1 ≤ G₀.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hG0_ne)
    have hgain := gain_thresholdGreedy f k sample ∅ (guessThreshold v k ε j)
    rw [hf0, Finset.card_empty, Nat.sub_zero, zero_add] at hgain
    have hτ_nn : 0 ≤ guessThreshold v k ε j := by unfold guessThreshold; positivity
    have h1 : guessThreshold v k ε j ≤ f G₀ := by
      have hge1 : (1 : ℝ) ≤ (G₀.card : ℝ) := by exact_mod_cast hG0_card
      nlinarith
    have hsub : G₀ ⊆ twoRoundWithGuess f k (guessThreshold v k ε j) sample machines := by
      rw [twoRoundWithGuess_eq, roundStage_eq]
      exact subset_thresholdGreedy f k _ G₀ _
    exact h1.trans (hmono hsub)

/-- Probability that an independent `Bernoulli(p)` sample misses a subset `A` of indices
is `(1 - p)^|A| ≤ exp (-p * |A|)`. -/
private theorem bernPiPMF_miss_set_le {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1) (A : Finset (Fin n)) :
    ((bernPiPMF n p hp).toOuterMeasure {bits | ∀ i ∈ A, bits i = false}).toReal ≤
      Real.exp (-((p : ℝ) * (A.card : ℝ))) := by
  have h1 : ((bernPiPMF n p hp).toOuterMeasure {bits | ∀ i ∈ A, bits i = false}).toReal =
      (1 - (p : ℝ)) ^ A.card := by
    rw [toOuterMeasure_apply_toReal]
    let g : Fin n → Bool → ℝ := fun i b =>
      if i ∈ A then (if b = false then (coinPMF p hp false).toReal else 0)
      else (coinPMF p hp b).toReal
    have hsum : ∑ bits : Fin n → Bool,
        (@ite _ (bits ∈ {bits : Fin n → Bool | ∀ i ∈ A, bits i = false})
          (Classical.propDecidable _) ((bernPiPMF n p hp bits).toReal) 0) =
        ∑ bits : Fin n → Bool, ∏ i : Fin n, g i (bits i) := by
      refine Finset.sum_congr rfl fun bits _ => ?_
      by_cases hall : ∀ i ∈ A, bits i = false
      · have hmem : bits ∈ {bits : Fin n → Bool | ∀ i ∈ A, bits i = false} := hall
        rw [ite_eq_left hmem, bernPiPMF_apply, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [g]
        by_cases hi : i ∈ A
        · rw [ite_eq_left hi, ite_eq_left (hall i hi), hall i hi]
        · rw [ite_eq_right hi]
      · have hnot : bits ∉ {bits : Fin n → Bool | ∀ i ∈ A, bits i = false} := hall
        rw [ite_eq_right hnot]
        push Not at hall
        obtain ⟨i, hiA, hbi⟩ := hall
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        dsimp only [g]
        rw [ite_eq_left hiA, ite_eq_right hbi]
    rw [hsum, ← Fintype.prod_sum g]
    have hfactor : ∀ i : Fin n, ∑ b : Bool, g i b = if i ∈ A then 1 - (p : ℝ) else 1 := by
      intro i
      dsimp only [g]
      rw [Fintype.sum_bool, coinPMF_true_toReal, coinPMF_false_toReal]
      by_cases hi : i ∈ A <;> simp [hi]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2
    ext i
    simp
  rw [h1]
  have hp1 : (p : ℝ) ≤ 1 := hp
  have hstep : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
    linarith [Real.add_one_le_exp (-(p : ℝ))]
  calc (1 - (p : ℝ)) ^ A.card
      ≤ (Real.exp (-(p : ℝ))) ^ A.card := pow_le_pow_left₀ (by linarith) hstep A.card
    _ = Real.exp (-((p : ℝ) * (A.card : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Lemma `lem:close-guess`** (`main.tex:378-384`):
For any dense input (`IsDenseInput f order.toFinset k`) with `f ∅ = 0`, `2 ≤ k`, `0 < ε ≤ 1`,
and `order.Nodup`, Algorithm 6 returns a `(1/2 - ε)`-approximation of cardinality at most `k`
with probability at least `1 - exp (-4k)` under `PartitionAndSample`. -/
theorem denseTwoRoundAlg_approx_prob {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : f ∅ = 0)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {order : List α} (horder : order.Nodup)
    (hdense : IsDenseInput f order.toFinset k) :
    1 - Real.exp (-(4 * (k : ℝ))) ≤
      ((partitionAndSamplePMF order.length k m).toOuterMeasure
        {p | let G := denseTwoRoundAlg f k ε (sampledSublist order p.1)
               (machineSublist order p.2)
             G.card ≤ k ∧ (1 / 2 - ε) * optVal f order.toFinset k ≤ f G}).toReal := by
  set n := order.length
  set V := order.toFinset
  set E : Set ((Fin n → Bool) × (Fin n → Fin m)) :=
    {p | let G := denseTwoRoundAlg f k ε (sampledSublist order p.1) (machineSublist order p.2)
         G.card ≤ k ∧ (1 / 2 - ε) * optVal f V k ≤ f G}
  have hcompl := toOuterMeasure_toReal_add_compl (partitionAndSamplePMF n k m) E
  suffices hbad : ((partitionAndSamplePMF n k m).toOuterMeasure Eᶜ).toReal ≤
      Real.exp (-(4 * (k : ℝ))) by linarith
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · -- When `n = 0`, `order = []`, `V = ∅`, `optVal = 0`, so `E = Set.univ` and `Eᶜ = ∅`.
    have hV_empty : V = ∅ := by
      have hlen : order = [] := List.eq_nil_of_length_eq_zero hn0
      simp [V, hlen]
    have hOPT0 : optVal f V k = 0 := by
      rw [hV_empty]
      apply le_antisymm
      · refine optVal_le fun S hS _ => ?_
        rw [Finset.subset_empty.mp hS, hf0]
      · exact hf0 ▸ empty_le_optVal f ∅ k
    have hEc_empty : Eᶜ = ∅ := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not, E,
        Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · unfold denseTwoRoundAlg
        refine card_bestOfList_le f fun G hG => ?_
        rw [List.mem_map] at hG
        obtain ⟨_, _, rfl⟩ := hG
        rw [twoRoundWithGuess_eq]
        exact card_roundStage_le f _ (by simp) _ _
      · rw [hOPT0, mul_zero]
        exact hf0.ge.trans (hmono (Finset.empty_subset _))
    rw [hEc_empty]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => order[i] ∈ largeElems f V k
    have hA_card : A.card = (largeElems f V k).card := by
      have hinj : Function.Injective (fun i : Fin n => order[i]) := fun i j hij =>
        Fin.ext ((List.Nodup.getElem_inj_iff horder).mp hij)
      rw [← Finset.card_image_of_injective A hinj]
      congr 1
      ext x
      simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have hxV : x ∈ V := (Finset.mem_filter.mp hx).1
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxV)
        exact ⟨⟨idx, hidx⟩, hx, rfl⟩
    have hV_card : V.card = n := List.toFinset_card_of_nodup horder
    have hsub_miss : Eᶜ ⊆ {p | ∀ i ∈ A, p.1 i = false} := by
      intro p hp
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq] at hp
      intro i hiA
      by_contra htrue
      have hbi : p.1 i = true := by cases h : p.1 i <;> simp_all
      have hmemS : order[i] ∈ sampledSublist order p.1 := by
        rw [sampledSublist_eq, List.mem_map]
        exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hbi⟩, rfl⟩
      have hlarge : optVal f V k / (2 * (k : ℝ)) ≤ f {order[i]} := by
        have hi' : order[i] ∈ largeElems f V k := (Finset.mem_filter.mp hiA).2
        simpa [largeElems] using (Finset.mem_filter.mp hi').2
      have hv_lo : optVal f V k / (2 * (k : ℝ)) ≤ maxSingletonVal f (sampledSublist order p.1) :=
        hlarge.trans (le_maxSingletonVal f hmemS)
      exact hp (denseTwoRoundAlg_approx_of_v_bounds hf hmono hf0 hk hε0 hε1
        (fun e he => machineSublist_cover order p.2 he) hv_lo)
    have hmono_m := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((partitionAndSamplePMF n k m).toOuterMeasure.mono hsub_miss)
    refine hmono_m.trans ?_
    have hmarg : ((partitionAndSamplePMF n k m).toOuterMeasure
          {p | ∀ i ∈ A, p.1 i = false}).toReal =
        ((samplePMF n k).toOuterMeasure {bits | ∀ i ∈ A, bits i = false}).toReal := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bits _ => ?_
      by_cases hb : ∀ i ∈ A, bits i = false
      · have h1 : bits ∈ {b : Fin n → Bool | ∀ i ∈ A, b i = false} := hb
        have h2 : ∀ assign : Fin n → Fin m,
            (bits, assign) ∈ {p : (Fin n → Bool) × (Fin n → Fin m) | ∀ i ∈ A, p.1 i = false} :=
          fun _ => hb
        rw [ite_eq_left h1]
        have hrow : ∑ assign : Fin n → Fin m,
            (@ite _ ((bits, assign) ∈ {p : (Fin n → Bool) × (Fin n → Fin m) |
              ∀ i ∈ A, p.1 i = false}) (Classical.propDecidable _)
              ((partitionAndSamplePMF n k m (bits, assign)).toReal) 0) =
            ∑ assign : Fin n → Fin m,
              (samplePMF n k bits).toReal * (partitionPMF n m assign).toReal :=
          Finset.sum_congr rfl fun assign _ => by
            rw [ite_eq_left (h2 assign), partitionAndSamplePMF_apply_toReal]
        rw [hrow, ← Finset.mul_sum, sum_toReal (partitionPMF n m), mul_one]
      · have h1 : bits ∉ {b : Fin n → Bool | ∀ i ∈ A, b i = false} := hb
        have h2 : ∀ assign : Fin n → Fin m,
            (bits, assign) ∉ {p : (Fin n → Bool) × (Fin n → Fin m) | ∀ i ∈ A, p.1 i = false} :=
          fun _ => hb
        rw [ite_eq_right h1]
        refine Finset.sum_eq_zero fun assign _ => ?_
        rw [ite_eq_right (h2 assign)]
    rw [hmarg, samplePMF_eq]
    rcases le_or_gt (4 * Real.sqrt ((k : ℝ) / (n : ℝ))) 1 with hp_le | hp_gt
    · refine (bernPiPMF_miss_set_le (sampleProbNN n k) (sampleProbNN_le_one n k) A).trans
        (Real.exp_le_exp.mpr ?_)
      have hdense' : Real.sqrt ((n : ℝ) * (k : ℝ)) ≤ (A.card : ℝ) := by
        rw [hA_card, ← hV_card]; exact hdense
      have hp_eq : (sampleProbNN n k : ℝ) = 4 * Real.sqrt ((k : ℝ) / (n : ℝ)) := by
        rw [sampleProbNN_coe, sampleProb_eq, min_eq_right hp_le]
      rw [hp_eq]
      have hprod : 4 * Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) * (k : ℝ)) =
          4 * (k : ℝ) := by
        have hn0' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        rw [Real.sqrt_div (Nat.cast_nonneg k), Real.sqrt_mul hn0'.le]
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0').ne'
        have hsk : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
        field_simp [hsn]; rw [hsk]
      have hmul : 4 * (k : ℝ) ≤ 4 * Real.sqrt ((k : ℝ) / (n : ℝ)) * (A.card : ℝ) := by
        rw [← hprod]; exact mul_le_mul_of_nonneg_left hdense' (by positivity)
      linarith
    · have hp1 : sampleProbNN n k = 1 := sampleProbNN_eq_one_of_one_le hp_gt.le
      have hA_ne : A.Nonempty := by
        have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        have hcard_pos : 0 < (A.card : ℝ) :=
          hsqrt_pos.trans_le (by rw [hA_card, ← hV_card]; exact hdense)
        exact Finset.card_pos.mp (by exact_mod_cast hcard_pos)
      obtain ⟨i₀, hi₀⟩ := hA_ne
      have hzero : ((bernPiPMF n (sampleProbNN n k) (sampleProbNN_le_one n k)).toOuterMeasure
            {bits | ∀ i ∈ A, bits i = false}).toReal = 0 := by
        rw [toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun bits _ => ?_
        by_cases hb : ∀ i ∈ A, bits i = false
        · have h1 : bits ∈ {b : Fin n → Bool | ∀ i ∈ A, b i = false} := hb
          rw [ite_eq_left h1]
          have hpmf0 : bernPiPMF n (sampleProbNN n k) (sampleProbNN_le_one n k) bits = 0 := by
            rw [bernPiPMF_apply]
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            rw [hb i₀ hi₀, coinPMF_false, hp1]; simp
          simp [hpmf0]
        · have h1 : bits ∉ {b : Fin n → Bool | ∀ i ∈ A, b i = false} := hb
          rw [ite_eq_right h1]
      rw [hzero]
      exact (Real.exp_pos _).le

/-! ## Dense memory bound (`main.tex:386-391`) via stopping-time conditioning -/

/-- **Dense memory Lemma** (`main.tex:386-391`):
When the ground set `order` is ordered in non-increasing order of `f({e})` (equivalently,
each machine locally sorts `S` in decreasing order of `f({e})`), the total number of filtered
elements sent to the central machine `C` across all `L = numGuesses k ε` thresholds in
Algorithm 6 is at most `3 L √(nk)` with probability at least
`1 - exp (-4k) - L * exp (-(2 - log 2) * k)`. -/
theorem denseTwoRoundAlg_memory_prob {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    {order : List α} (horder : order.Nodup)
    (hsorted : order.Pairwise (fun a b => f {b} ≤ f {a}))
    (hkn : k ≤ order.length) :
    1 - Real.exp (-(4 * (k : ℝ))) -
        (numGuesses k ε : ℝ) * Real.exp (-((2 - Real.log 2) * (k : ℝ))) ≤
      ((partitionAndSamplePMF order.length k m).toOuterMeasure
        {p | (denseTwoRoundSentCard f k ε (sampledSublist order p.1)
          (machineSublist order p.2) : ℝ) ≤
          3 * (numGuesses k ε : ℝ) * Real.sqrt ((order.length : ℝ) * (k : ℝ))}).toReal := by
  set n := order.length
  set L := numGuesses k ε
  have hn_pos : 0 < n := lt_of_lt_of_le hk hkn
  let a₀ : Fin n → Fin m := fun _ => 0
  have hcard_indep : ∀ (bits : Fin n → Bool) (assign : Fin n → Fin m),
      denseTwoRoundSentCard f k ε (sampledSublist order bits) (machineSublist order assign) =
      denseTwoRoundSentCard f k ε (sampledSublist order bits) (machineSublist order a₀) := by
    intro bits assign
    unfold denseTwoRoundSentCard
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [roundStageCentralInput_length_eq, roundStageCentralInput_length_eq]
  set E_good : Set ((Fin n → Bool) × (Fin n → Fin m)) :=
    {p | (denseTwoRoundSentCard f k ε (sampledSublist order p.1)
      (machineSublist order p.2) : ℝ) ≤ 3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ))}
  have hcompl := toOuterMeasure_toReal_add_compl (partitionAndSamplePMF n k m) E_good
  suffices hbad_S : ((samplePMF n k).toOuterMeasure
      {bits | 3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) <
        (denseTwoRoundSentCard f k ε (sampledSublist order bits)
          (machineSublist order a₀) : ℝ)}).toReal ≤
      Real.exp (-(4 * (k : ℝ))) + (L : ℝ) * Real.exp (-((2 - Real.log 2) * (k : ℝ))) by
    have hmarg : ((partitionAndSamplePMF n k m).toOuterMeasure E_goodᶜ).toReal =
        ((samplePMF n k).toOuterMeasure
          {bits | 3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) <
            (denseTwoRoundSentCard f k ε (sampledSublist order bits)
              (machineSublist order a₀) : ℝ)}).toReal := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bits _ => ?_
      have hmem : ∀ assign, ((bits, assign) ∈ E_goodᶜ) ↔
          3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) <
            (denseTwoRoundSentCard f k ε (sampledSublist order bits)
              (machineSublist order a₀) : ℝ) := fun assign => by
        simp only [E_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hcard_indep bits assign]
      by_cases hb : 3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) <
          (denseTwoRoundSentCard f k ε (sampledSublist order bits)
            (machineSublist order a₀) : ℝ)
      · rw [ite_eq_left (show bits ∈ {b : Fin n → Bool |
            3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) <
              (denseTwoRoundSentCard f k ε (sampledSublist order b)
                (machineSublist order a₀) : ℝ)} from hb)]
        have hrow : ∑ assign : Fin n → Fin m,
            (@ite _ ((bits, assign) ∈ E_goodᶜ) (Classical.propDecidable _)
              ((partitionAndSamplePMF n k m (bits, assign)).toReal) 0) =
            ∑ assign : Fin n → Fin m,
              (samplePMF n k bits).toReal * (partitionPMF n m assign).toReal :=
          Finset.sum_congr rfl fun assign _ => by
            rw [ite_eq_left ((hmem assign).mpr hb), partitionAndSamplePMF_apply_toReal]
        rw [hrow, ← Finset.mul_sum, sum_toReal (partitionPMF n m), mul_one]
      · rw [ite_eq_right (show bits ∉ {b : Fin n → Bool |
            3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) <
              (denseTwoRoundSentCard f k ε (sampledSublist order b)
                (machineSublist order a₀) : ℝ)} from hb)]
        refine Finset.sum_eq_zero fun assign _ => ?_
        rw [ite_eq_right (fun h => hb ((hmem assign).mp h))]
    linarith
  rcases le_or_gt (4 * Real.sqrt ((k : ℝ) / (n : ℝ))) 1 with hp_le | hp_gt
  · let mTop : ℕ := min n (Nat.ceil (Real.sqrt ((n : ℝ) * (k : ℝ))))
    let topSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < mTop
    let E_none : Set (Fin n → Bool) := {bits | ∀ i ∈ topSet, bits i = false}
    let A_r : ℕ → Set (Fin n → Bool) := fun r =>
      {bits | (∀ i : Fin n, i.1 < r → bits i = false) ∧ ∃ hr : r < n, bits ⟨r, hr⟩ = true}
    let E_j : Fin L → Set (Fin n → Bool) := fun idx =>
      {bits | 3 * Real.sqrt ((n : ℝ) * (k : ℝ)) <
        ((roundStageCentralInput f k
          (guessThreshold (maxSingletonVal f (sampledSublist order bits)) k ε (idx.1 + 1)) ∅
          (sampledSublist order bits) (machineSublist order a₀)).length : ℝ)}
    have hmTop_eq : mTop = Nat.ceil (Real.sqrt ((n : ℝ) * (k : ℝ))) := by
      refine min_eq_right ?_
      rw [Nat.ceil_le]
      rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
      have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have htopSet_card : topSet.card = mTop := by
      have hbij : topSet = (Finset.range mTop).attach.image (fun j =>
          ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) (min_le_left _ _)⟩) := by
        ext i
        simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        exact ⟨fun hi => ⟨i.1, hi, rfl⟩, fun ⟨j, hj, hEq⟩ => hEq ▸ hj⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro ⟨a, _⟩ ⟨b, _⟩ hab; simp only [Fin.mk.injEq] at hab; exact Subtype.ext hab
    have hE_none : ((samplePMF n k).toOuterMeasure E_none).toReal ≤ Real.exp (-(4 * (k : ℝ))) := by
      rw [samplePMF_eq]
      refine (bernPiPMF_miss_set_le (sampleProbNN n k) (sampleProbNN_le_one n k) topSet).trans
        (Real.exp_le_exp.mpr ?_)
      have hp_eq : (sampleProbNN n k : ℝ) = 4 * Real.sqrt ((k : ℝ) / (n : ℝ)) := by
        rw [sampleProbNN_coe, sampleProb_eq, min_eq_right hp_le]
      rw [hp_eq, htopSet_card, hmTop_eq]
      have hceil : Real.sqrt ((n : ℝ) * (k : ℝ)) ≤ (Nat.ceil (Real.sqrt ((n : ℝ) * (k : ℝ))) : ℝ) :=
        Nat.le_ceil _
      have hprod : 4 * Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) * (k : ℝ)) =
          4 * (k : ℝ) := by
        have hn0' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        rw [Real.sqrt_div (Nat.cast_nonneg k), Real.sqrt_mul hn0'.le]
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0').ne'
        have hsk : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
        field_simp [hsn]; rw [hsk]
      have hmul := mul_le_mul_of_nonneg_left hceil
        (by positivity : 0 ≤ 4 * Real.sqrt ((k : ℝ) / (n : ℝ)))
      linarith
    have hE_j_bound : ∀ idx : Fin L,
        ((samplePMF n k).toOuterMeasure (E_j idx ∩ E_noneᶜ)).toReal ≤
          Real.exp (-((2 - Real.log 2) * (k : ℝ))) := by
      intro idx
      have hdisj_cover : ∀ bits ∈ E_noneᶜ, ∃ r < mTop, bits ∈ A_r r := by
        intro bits hbits
        simp only [E_none, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hbits
        obtain ⟨i, hi_top, hbi⟩ := hbits
        have hi_lt : i.1 < mTop := (Finset.mem_filter.mp hi_top).2
        have hex : ∃ r, ∃ hr : r < n, bits ⟨r, hr⟩ = true :=
          ⟨i.1, i.2, by cases h : bits i <;> simp_all⟩
        let r := Nat.find hex
        have hr_spec := Nat.find_spec hex
        have hr_le : r ≤ i.1 := Nat.find_min' hex ⟨i.2, by cases h : bits i <;> simp_all⟩
        refine ⟨r, lt_of_le_of_lt hr_le hi_lt, ?_, hr_spec⟩
        intro j hj
        have hnot := Nat.find_min hex hj
        push Not at hnot
        have hj' := hnot j.2
        cases h : bits j <;> simp_all
      have hper_r : ∀ r (hr_top : r < mTop),
          ((samplePMF n k).toOuterMeasure (E_j idx ∩ A_r r)).toReal ≤
            ((samplePMF n k).toOuterMeasure (A_r r)).toReal *
              Real.exp (-((2 - Real.log 2) * (k : ℝ))) := by
        intro r hr_top
        have hrn : r < n := lt_of_lt_of_le hr_top (min_le_left _ _)
        let suff : List α := order.drop (r + 1)
        have hsuff_len : suff.length = n - (r + 1) := List.length_drop
        have hsuff_nodup : suff.Nodup := horder.sublist (List.drop_sublist _ _)
        let vr : ℝ := f {order[r]'hrn}
        let τr : ℝ := guessThreshold vr k ε (idx.1 + 1)
        let Ginit : Finset α := thresholdGreedyStep f k τr ∅ (order[r]'hrn)
        let splitEquiv : (Fin (r + 1) → Bool) × (Fin suff.length → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun ⟨bpre, bsuf⟩ i =>
              if h : i.1 < r + 1 then bpre ⟨i.1, h⟩
              else bsuf ⟨i.1 - (r + 1), by omega⟩
            invFun := fun bits =>
              (fun j => bits ⟨j.1, by omega⟩, fun j => bits ⟨r + 1 + j.1, by omega⟩)
            left_inv := fun ⟨bpre, bsuf⟩ => by
              ext j
              · simp [j.2]
              · have hge : ¬(r + 1 + j.1 < r + 1) := by omega
                simp [hge]
            right_inv := fun bits => by
              ext i
              by_cases h : i.1 < r + 1
              · dsimp only; rw [dite_eq_left h]
              · dsimp only; rw [dite_eq_right h]; congr 1; exact Fin.ext (by dsimp only; omega) }
        have hsplit_apply : ∀ (bpre : Fin (r + 1) → Bool) (bsuf : Fin suff.length → Bool)
            (i : Fin n), splitEquiv (bpre, bsuf) i =
              if h : i.1 < r + 1 then bpre ⟨i.1, h⟩ else bsuf ⟨i.1 - (r + 1), by omega⟩ :=
          fun _ _ _ => rfl
        let pre₀ : Fin (r + 1) → Bool := fun j => decide (j.1 = r)
        have hAr_iff : ∀ (bpre : Fin (r + 1) → Bool) (bsuf : Fin suff.length → Bool),
            splitEquiv (bpre, bsuf) ∈ A_r r ↔ bpre = pre₀ := by
          intro bpre bsuf
          constructor
          · intro ⟨h0, _, hr1⟩
            ext j; simp only [pre₀]
            by_cases hjr : j.1 = r
            · have hlt : r < r + 1 := Nat.lt_succ_self r
              have hval : splitEquiv (bpre, bsuf) ⟨r, hrn⟩ = bpre ⟨r, hlt⟩ := by
                rw [hsplit_apply, dite_eq_left hlt]
              have heq : j = ⟨r, hlt⟩ := Fin.ext hjr
              rw [heq, ← hval, hr1]; simp
            · have hlt : j.1 < r := by omega
              have hval : splitEquiv (bpre, bsuf) ⟨j.1, by omega⟩ = bpre j := by
                rw [hsplit_apply, dite_eq_left j.2]
              rw [← hval, h0 ⟨j.1, by omega⟩ hlt, decide_eq_false hjr]
          · rintro rfl
            refine ⟨fun i hi => ?_, hrn, ?_⟩
            · have hi' : i.1 < r + 1 := by omega
              rw [hsplit_apply, dite_eq_left hi']
              simp [pre₀, Nat.ne_of_lt hi]
            · rw [hsplit_apply, dite_eq_left (show r < r + 1 by omega)]
              simp [pre₀]
        have hpmf_split : ∀ (bpre : Fin (r + 1) → Bool) (bsuf : Fin suff.length → Bool),
            (samplePMF n k (splitEquiv (bpre, bsuf))).toReal =
            (bernPiPMF (r + 1) (sampleProbNN n k) (sampleProbNN_le_one n k) bpre).toReal *
              (bernPiPMF suff.length (sampleProbNN n k) (sampleProbNN_le_one n k) bsuf).toReal := by
          intro bpre bsuf
          rw [samplePMF_eq, bernPiPMF_apply, bernPiPMF_apply, bernPiPMF_apply, ← ENNReal.toReal_mul]
          congr 1
          let eFin : Fin (r + 1) ⊕ Fin suff.length ≃ Fin n :=
            { toFun := fun x => match x with
                | Sum.inl j => ⟨j.1, by omega⟩
                | Sum.inr j => ⟨r + 1 + j.1, by omega⟩
              invFun := fun i =>
                if h : i.1 < r + 1 then Sum.inl ⟨i.1, h⟩
                else Sum.inr ⟨i.1 - (r + 1), by omega⟩
              left_inv := fun x => by
                cases x with
                | inl j => dsimp only; rw [dite_eq_left j.2]
                | inr j =>
                  have hge : ¬(r + 1 + j.1 < r + 1) := by omega
                  dsimp only; rw [dite_eq_right hge]; congr 1; exact Fin.ext (by simp)
              right_inv := fun i => by
                by_cases h : i.1 < r + 1
                · dsimp only; rw [dite_eq_left h]
                · dsimp only; rw [dite_eq_right h]; exact Fin.ext (by dsimp only; omega) }
          have heFin_inl : ∀ j : Fin (r + 1), eFin (Sum.inl j) = ⟨j.1, by omega⟩ := fun _ => rfl
          have heFin_inr : ∀ j : Fin suff.length, eFin (Sum.inr j) = ⟨r + 1 + j.1, by omega⟩ :=
            fun _ => rfl
          rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            rw [heFin_inl, hsplit_apply, dite_eq_left j.2]
          · refine Finset.prod_congr rfl fun j _ => ?_
            have hge : ¬(r + 1 + j.1 < r + 1) := by omega
            rw [heFin_inr, hsplit_apply, dite_eq_right hge]
            congr 2; exact Fin.ext (by simp)
        have hsublist_eq : ∀ bsuf : Fin suff.length → Bool,
            sampledSublist order (splitEquiv (pre₀, bsuf)) =
              order[r]'hrn :: sampledSublist suff bsuf := by
          intro bsuf
          rw [sampledSublist_eq, sampledSublist_eq]
          have hfilter_eq : (List.finRange n).filter (fun i => splitEquiv (pre₀, bsuf) i) =
              ⟨r, hrn⟩ :: ((List.finRange suff.length).filter (fun j => bsuf j)).map
                (fun j => ⟨r + 1 + j.1, by omega⟩) := by
            have hpw_r : (⟨r, hrn⟩ :: ((List.finRange suff.length).filter (fun j => bsuf j)).map
                (fun j => (⟨r + 1 + j.1, by omega⟩ : Fin n))).Pairwise (· < ·) := by
              rw [List.pairwise_cons]
              refine ⟨fun x hx => ?_, ?_⟩
              · rw [List.mem_map] at hx; obtain ⟨j, _, rfl⟩ := hx
                exact Fin.mk_lt_mk.mpr (by omega)
              · exact ((List.pairwise_lt_finRange suff.length).sublist List.filter_sublist).map
                  (fun j => (⟨r + 1 + j.1, by omega⟩ : Fin n))
                  (fun a b hab => Fin.mk_lt_mk.mpr (by omega))
            have hlist_eq : ∀ {l₁ l₂ : List (Fin n)}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
                (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
              intro l₁
              induction l₁ with
              | nil =>
                intro l₂ _ _ hm
                cases l₂ with
                | nil => rfl
                | cons b _ => exact absurd ((hm b).mpr (List.mem_cons_self ..)) (by simp)
              | cons a t₁ ih =>
                intro l₂ h1 h2 hm
                cases l₂ with
                | nil => exact absurd ((hm a).mp (List.mem_cons_self ..)) (by simp)
                | cons b t₂ =>
                  rw [List.pairwise_cons] at h1 h2
                  have hab : a = b := le_antisymm
                    (by rcases List.mem_cons.mp ((hm b).mpr (List.mem_cons_self ..)) with rfl | hb
                        · exact le_rfl
                        · exact (h1.1 b hb).le)
                    (by rcases List.mem_cons.mp ((hm a).mp (List.mem_cons_self ..)) with rfl | ha
                        · exact le_rfl
                        · exact (h2.1 a ha).le)
                  subst hab; congr 1
                  refine ih h1.2 h2.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
                  · rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx)) with rfl | hx'
                    · exact absurd rfl (h1.1 x hx).ne'
                    · exact hx'
                  · rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx'
                    · exact absurd rfl (h2.1 x hx).ne'
                    · exact hx'
            refine hlist_eq ((List.pairwise_lt_finRange n).sublist List.filter_sublist) hpw_r ?_
            intro i
            simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.mem_map]
            rw [hsplit_apply]
            by_cases hi : i.1 < r + 1
            · rw [dite_eq_left hi]
              simp only [pre₀, decide_eq_true_eq]
              constructor
              · intro hEq; left; exact Fin.ext hEq
              · rintro (rfl | ⟨j, _, hEq⟩)
                · rfl
                · have := congrArg Fin.val hEq; dsimp only at this; omega
            · rw [dite_eq_right hi]
              constructor
              · intro hbi; right
                refine ⟨⟨i.1 - (r + 1), by omega⟩, hbi, Fin.ext (by dsimp only; omega)⟩
              · rintro (rfl | ⟨j, hbj, hEq⟩)
                · dsimp only at hi; omega
                · have hval : i.1 = r + 1 + j.1 := by simpa using (congrArg Fin.val hEq).symm
                  have hidx : (⟨i.1 - (r + 1), by omega⟩ : Fin suff.length) = j :=
                    Fin.ext (by dsimp only; omega)
                  rwa [hidx]
          rw [hfilter_eq, List.map_cons, List.map_map]
          congr 1
          refine List.map_congr_left fun j _ => ?_
          simp [suff]
        have hv_eq : ∀ bsuf : Fin suff.length → Bool,
            maxSingletonVal f (sampledSublist order (splitEquiv (pre₀, bsuf))) = vr := by
          intro bsuf
          rw [hsublist_eq bsuf]
          refine maxSingletonVal_cons_of_sorted (hf0.trans (hmono (Finset.empty_subset _))) ?_
          intro x hx
          have hx_suff : x ∈ suff := sampledSublist_mem_ground hx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx_suff
          rw [List.pairwise_iff_getElem] at hsorted
          have hget : suff[j]'hj = order[r + 1 + j]'(by omega) := List.getElem_drop
          rw [hget]
          exact hsorted r (r + 1 + j) hrn (by omega) (by omega)
        let E_suf : Set (Fin suff.length → Bool) :=
          {bsuf | let G₀ := thresholdGreedy f k (sampledSublist suff bsuf) Ginit τr
                  G₀.card < k ∧
                  Real.sqrt ((n : ℝ) * (k : ℝ)) ≤
                    ((Finset.univ.filter (fun j : Fin suff.length =>
                      suff[j] ∉ Ginit ∧ τr ≤ marginalGain f G₀ suff[j])).card : ℝ)}
        have hbad_imp : ∀ bsuf : Fin suff.length → Bool,
            splitEquiv (pre₀, bsuf) ∈ E_j idx → bsuf ∈ E_suf := by
          intro bsuf hmem
          simp only [E_j, Set.mem_ofPred_eq] at hmem
          rw [hv_eq bsuf, roundStageCentralInput_length_eq] at hmem
          dsimp only at hmem
          have hG0_eq : thresholdGreedy f k (sampledSublist order (splitEquiv (pre₀, bsuf))) ∅ τr =
              thresholdGreedy f k (sampledSublist suff bsuf) Ginit τr := by
            rw [hsublist_eq bsuf, thresholdGreedy_cons]
          rw [hG0_eq] at hmem
          set G₀ := thresholdGreedy f k (sampledSublist suff bsuf) Ginit τr
          by_cases hcard : G₀.card < k
          · simp only [hcard, ↓reduceIte] at hmem
            refine ⟨hcard, ?_⟩
            let F_all := Finset.univ.filter (fun j : Fin n =>
              @decide (τr ≤ marginalGain f G₀ order[j]) (Classical.dec _))
            let F_pre := Finset.univ.filter (fun j : Fin n => j.1 < r + 1)
            let F_suf := Finset.univ.filter (fun j : Fin suff.length =>
              suff[j] ∉ Ginit ∧ τr ≤ marginalGain f G₀ suff[j])
            have hcard_all : F_all.card ≤ F_pre.card + F_suf.card := by
              have hsub_u : F_all ⊆ F_pre ∪ F_suf.image (fun j => ⟨r + 1 + j.1, by omega⟩) := by
                intro j hj
                by_cases hjr : j.1 < r + 1
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr⟩)
                · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
                  refine ⟨⟨j.1 - (r + 1), by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
                  have hget : suff[(⟨j.1 - (r + 1), by omega⟩ : Fin suff.length)] = order[j] := by
                    have h1 : suff[j.1 - (r + 1)]'(by omega) =
                        order[r + 1 + (j.1 - (r + 1))]'(by omega) := List.getElem_drop
                    change suff[j.1 - (r + 1)]'(by omega) = order[j]
                    rw [h1]; congr 1; omega
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
                  · intro hmemG
                    have hsubG : Ginit ⊆ {order[r]'hrn} := by
                      dsimp only [Ginit]
                      by_cases hc : τr ≤ marginalGain f ∅ (order[r]'hrn) ∧ (∅ : Finset α).card < k
                      · rw [thresholdGreedyStep_of_pos hc]; simp
                      · rw [thresholdGreedyStep_of_neg hc]; simp
                    have heq : order[j] = order[r]'hrn := by
                      rw [hget] at hmemG
                      exact Finset.mem_singleton.mp (hsubG hmemG)
                    have := (List.Nodup.getElem_inj_iff horder).mp heq
                    omega
                  · rw [hget]; simpa using (Finset.mem_filter.mp hj).2
              calc F_all.card
                  ≤ (F_pre ∪ F_suf.image (fun j => (⟨r + 1 + j.1, by omega⟩ : Fin n))).card :=
                    Finset.card_le_card hsub_u
                _ ≤ F_pre.card +
                    (F_suf.image (fun j => (⟨r + 1 + j.1, by omega⟩ : Fin n))).card :=
                    Finset.card_union_le _ _
                _ = F_pre.card + F_suf.card := by
                    congr 1
                    exact Finset.card_image_of_injective _ fun a b hab => by
                      simp only [Fin.mk.injEq] at hab; exact Fin.ext (by omega)
            have hpre_card : F_pre.card = r + 1 := by
              have hbij : F_pre = (Finset.range (r + 1)).attach.image
                  (fun j => ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩) := by
                ext i
                simp only [F_pre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
                exact ⟨fun hi => ⟨i.1, hi, rfl⟩, fun ⟨j, hj, hEq⟩ => hEq ▸ hj⟩
              rw [hbij, Finset.card_image_of_injective]
              · simp
              · intro ⟨a, _⟩ ⟨b, _⟩ hab; simp only [Fin.mk.injEq] at hab; exact Subtype.ext hab
            have hsqrt_ge_1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) := by
              rw [Real.le_sqrt zero_le_one (by positivity)]
              have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
              have h2 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              nlinarith
            have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
              have hle_mTop : r + 1 ≤ mTop := hr_top
              have hle_ceil : ((r + 1 : ℕ) : ℝ) ≤
                  (Nat.ceil (Real.sqrt ((n : ℝ) * (k : ℝ))) : ℝ) := by
                rw [← hmTop_eq]; exact_mod_cast hle_mTop
              have hceil_lt := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((n : ℝ) * (k : ℝ)))
              linarith
            have hcard_real : (F_all.card : ℝ) ≤ ((r + 1 : ℕ) : ℝ) + (F_suf.card : ℝ) := by
              rw [← hpre_card]; exact_mod_cast hcard_all
            linarith
          · simp only [hcard, ↓reduceIte, Nat.cast_zero] at hmem
            exact absurd hmem (not_lt.mpr (by positivity))
        have hAr_prob : ((samplePMF n k).toOuterMeasure (A_r r)).toReal =
            (bernPiPMF (r + 1) (sampleProbNN n k) (sampleProbNN_le_one n k) pre₀).toReal := by
          rw [toOuterMeasure_apply_toReal, ← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single pre₀]
          · have hterm : ∀ bsuf : Fin suff.length → Bool,
                (@ite _ (splitEquiv (pre₀, bsuf) ∈ A_r r) (Classical.propDecidable _)
                  ((samplePMF n k (splitEquiv (pre₀, bsuf))).toReal) 0) =
                (bernPiPMF (r + 1) (sampleProbNN n k) (sampleProbNN_le_one n k) pre₀).toReal *
                  (bernPiPMF suff.length (sampleProbNN n k)
                    (sampleProbNN_le_one n k) bsuf).toReal := by
              intro bsuf; rw [ite_eq_left ((hAr_iff pre₀ bsuf).mpr rfl), hpmf_split]
            simp_rw [hterm, ← Finset.mul_sum,
              sum_toReal (bernPiPMF suff.length (sampleProbNN n k) (sampleProbNN_le_one n k)),
              mul_one]
          · intro bpre _ hne
            refine Finset.sum_eq_zero fun bsuf _ => ?_
            rw [ite_eq_right (fun h => hne ((hAr_iff bpre bsuf).mp h))]
          · intro h; exact absurd (Finset.mem_univ pre₀) h
        rw [hAr_prob, toOuterMeasure_apply_toReal, ← Equiv.sum_comp splitEquiv,
          Fintype.sum_prod_type, Finset.sum_eq_single pre₀]
        · have hle_suf : ∑ bsuf : Fin suff.length → Bool,
              (@ite _ (splitEquiv (pre₀, bsuf) ∈ E_j idx ∩ A_r r) (Classical.propDecidable _)
                ((samplePMF n k (splitEquiv (pre₀, bsuf))).toReal) 0) ≤
              (bernPiPMF (r + 1) (sampleProbNN n k) (sampleProbNN_le_one n k) pre₀).toReal *
                ((bernPiPMF suff.length (sampleProbNN n k) (sampleProbNN_le_one n k)).toOuterMeasure
                  E_suf).toReal := by
            rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
            refine Finset.sum_le_sum fun bsuf _ => ?_
            by_cases hmem : splitEquiv (pre₀, bsuf) ∈ E_j idx ∩ A_r r
            · rw [ite_eq_left hmem, hpmf_split, ite_eq_left (hbad_imp bsuf hmem.1)]
            · rw [ite_eq_right hmem]; split_ifs <;> positivity
          refine hle_suf.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
          have htail := thresholdGreedy_filtered_tail_general (k := k) (τ := τr) hf (G := Ginit)
            hsuff_nodup (sampleProbNN n k) (sampleProbNN_le_one n k)
            (M := Real.sqrt ((n : ℝ) * (k : ℝ)))
          refine htail.trans_eq (congrArg Real.exp ?_)
          rw [sampleProbNN_coe]
          have hmul : (sampleProb n k / 2) * Real.sqrt ((n : ℝ) * (k : ℝ)) = 2 * (k : ℝ) := by
            rw [sampleProb_eq, min_eq_right hp_le]
            have hn0' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
            rw [Real.sqrt_div (Nat.cast_nonneg k), Real.sqrt_mul hn0'.le]
            have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0').ne'
            have hsk : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
            field_simp [hsn]; rw [hsk]; ring
          linarith
        · intro bpre _ hne
          refine Finset.sum_eq_zero fun bsuf _ => ?_
          rw [ite_eq_right (fun h => hne ((hAr_iff bpre bsuf).mp h.2))]
        · intro h; exact absurd (Finset.mem_univ pre₀) h
      have hsub_bi : E_j idx ∩ E_noneᶜ ⊆ ⋃ r ∈ Finset.range mTop, (E_j idx ∩ A_r r) := by
        intro bits ⟨hEj, hnot⟩
        obtain ⟨r, hr, hAr⟩ := hdisj_cover bits hnot
        exact Set.mem_biUnion (Finset.mem_range.mpr hr) ⟨hEj, hAr⟩
      have hsum_le : ((samplePMF n k).toOuterMeasure (E_j idx ∩ E_noneᶜ)).toReal ≤
          ∑ r ∈ Finset.range mTop, ((samplePMF n k).toOuterMeasure (E_j idx ∩ A_r r)).toReal := by
        have h1 := (samplePMF n k).toOuterMeasure.mono hsub_bi
        have h2 := MeasureTheory.measure_biUnion_finset_le (μ := (samplePMF n k).toOuterMeasure)
          (Finset.range mTop) (fun r => E_j idx ∩ A_r r)
        have h3 := ENNReal.toReal_mono
          (ENNReal.sum_ne_top.mpr fun _ _ => toOuterMeasure_ne_top _ _) (h1.trans h2)
        rwa [ENNReal.toReal_sum (fun _ _ => toOuterMeasure_ne_top _ _)] at h3
      have hAr_disj : ∀ r₁ ∈ Finset.range mTop, ∀ r₂ ∈ Finset.range mTop, r₁ ≠ r₂ →
          Disjoint (A_r r₁) (A_r r₂) := by
        intro r₁ _ r₂ _ hne
        rw [Set.disjoint_left]
        intro bits h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨_, hr1, htrue⟩ := h1
          rw [h2.1 ⟨r₁, hr1⟩ hlt] at htrue; cases htrue
        · obtain ⟨_, hr2, htrue⟩ := h2
          rw [h1.1 ⟨r₂, hr2⟩ hgt] at htrue; cases htrue
      have hAr_sum_le : ∑ r ∈ Finset.range mTop,
          ((samplePMF n k).toOuterMeasure (A_r r)).toReal ≤ 1 := by
        have hsum_eq : ∑ r ∈ Finset.range mTop,
            ((samplePMF n k).toOuterMeasure (A_r r)).toReal =
            ((samplePMF n k).toOuterMeasure (⋃ r ∈ Finset.range mTop, A_r r)).toReal := by
          rw [toOuterMeasure_apply_toReal]
          simp_rw [toOuterMeasure_apply_toReal]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun bits _ => ?_
          by_cases hex : ∃ r ∈ Finset.range mTop, bits ∈ A_r r
          · obtain ⟨r₀, hr₀, hmem₀⟩ := hex
            rw [ite_eq_left (Set.mem_iUnion₂.mpr ⟨r₀, hr₀, hmem₀⟩), Finset.sum_eq_single r₀]
            · rw [ite_eq_left hmem₀]
            · intro r hr hne
              rw [ite_eq_right (fun h => Set.disjoint_left.mp (hAr_disj r hr r₀ hr₀ hne) h hmem₀)]
            · intro h; exact absurd hr₀ h
          · rw [ite_eq_right (by simpa [Set.mem_iUnion] using hex)]
            refine Finset.sum_eq_zero fun r hr => ?_
            rw [ite_eq_right (fun h => hex ⟨r, hr, h⟩)]
        rw [hsum_eq]
        exact toOuterMeasure_toReal_le_one _ _
      calc ((samplePMF n k).toOuterMeasure (E_j idx ∩ E_noneᶜ)).toReal
          ≤ ∑ r ∈ Finset.range mTop, ((samplePMF n k).toOuterMeasure (E_j idx ∩ A_r r)).toReal :=
            hsum_le
        _ ≤ ∑ r ∈ Finset.range mTop,
              ((samplePMF n k).toOuterMeasure (A_r r)).toReal *
                Real.exp (-((2 - Real.log 2) * (k : ℝ))) :=
            Finset.sum_le_sum fun r hr => hper_r r (Finset.mem_range.mp hr)
        _ = (∑ r ∈ Finset.range mTop, ((samplePMF n k).toOuterMeasure (A_r r)).toReal) *
              Real.exp (-((2 - Real.log 2) * (k : ℝ))) := (Finset.sum_mul ..).symm
        _ ≤ 1 * Real.exp (-((2 - Real.log 2) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hAr_sum_le (Real.exp_pos _).le
        _ = Real.exp (-((2 - Real.log 2) * (k : ℝ))) := one_mul _
    have hbad_sub : {bits : Fin n → Bool | 3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) <
        (denseTwoRoundSentCard f k ε (sampledSublist order bits)
          (machineSublist order a₀) : ℝ)} ⊆
        E_none ∪ ⋃ idx ∈ (Finset.univ : Finset (Fin L)), (E_j idx ∩ E_noneᶜ) := by
      intro bits hbits
      by_cases hnone : bits ∈ E_none
      · exact Or.inl hnone
      · right
        simp only [Set.mem_ofPred_eq] at hbits
        by_contra hall
        simp only [Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and, Set.mem_inter_iff,
          Set.mem_compl_iff, not_exists, not_and] at hall
        have hle_each : ∀ idx : Fin L,
            ((roundStageCentralInput f k
              (guessThreshold (maxSingletonVal f (sampledSublist order bits)) k ε (idx.1 + 1)) ∅
              (sampledSublist order bits) (machineSublist order a₀)).length : ℝ) ≤
            3 * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
          intro idx; by_contra hgt; push Not at hgt; exact hall idx hgt hnone
        have hsum_le : (denseTwoRoundSentCard f k ε (sampledSublist order bits)
            (machineSublist order a₀) : ℝ) ≤ 3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
          unfold denseTwoRoundSentCard
          rw [Nat.cast_sum]
          calc ∑ idx : Fin L,
                ((roundStageCentralInput f k
                  (guessThreshold (maxSingletonVal f (sampledSublist order bits)) k ε (idx.1 + 1)) ∅
                  (sampledSublist order bits) (machineSublist order a₀)).length : ℝ)
              ≤ ∑ _idx : Fin L, 3 * Real.sqrt ((n : ℝ) * (k : ℝ)) :=
                Finset.sum_le_sum fun idx _ => hle_each idx
            _ = 3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        linarith
    have hunion_le : ((samplePMF n k).toOuterMeasure
        {bits | 3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) <
          (denseTwoRoundSentCard f k ε (sampledSublist order bits)
            (machineSublist order a₀) : ℝ)}).toReal ≤
        ((samplePMF n k).toOuterMeasure E_none).toReal +
          ∑ idx : Fin L, ((samplePMF n k).toOuterMeasure (E_j idx ∩ E_noneᶜ)).toReal := by
      have h1 := (samplePMF n k).toOuterMeasure.mono hbad_sub
      have h2 := MeasureTheory.measure_union_le (μ := (samplePMF n k).toOuterMeasure)
        E_none (⋃ idx ∈ (Finset.univ : Finset (Fin L)), (E_j idx ∩ E_noneᶜ))
      have h3 := MeasureTheory.measure_biUnion_finset_le (μ := (samplePMF n k).toOuterMeasure)
        (Finset.univ : Finset (Fin L)) (fun idx => E_j idx ∩ E_noneᶜ)
      have h4 := h1.trans (h2.trans (add_le_add le_rfl h3))
      have hne_sum : ∑ idx : Fin L, (samplePMF n k).toOuterMeasure (E_j idx ∩ E_noneᶜ) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ => toOuterMeasure_ne_top _ _
      have h5 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, hne_sum⟩) h4
      rwa [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) hne_sum,
        ENNReal.toReal_sum (fun _ _ => toOuterMeasure_ne_top _ _)] at h5
    refine hunion_le.trans (add_le_add hE_none ?_)
    calc ∑ idx : Fin L, ((samplePMF n k).toOuterMeasure (E_j idx ∩ E_noneᶜ)).toReal
        ≤ ∑ _idx : Fin L, Real.exp (-((2 - Real.log 2) * (k : ℝ))) :=
          Finset.sum_le_sum fun idx _ => hE_j_bound idx
      _ = (L : ℝ) * Real.exp (-((2 - Real.log 2) * (k : ℝ))) := by simp
  · have hp1 : sampleProbNN n k = 1 := sampleProbNN_eq_one_of_one_le hp_gt.le
    have hzero : ((samplePMF n k).toOuterMeasure
        {bits | 3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) <
          (denseTwoRoundSentCard f k ε (sampledSublist order bits)
            (machineSublist order a₀) : ℝ)}).toReal = 0 := by
      rw [toOuterMeasure_apply_toReal]
      refine Finset.sum_eq_zero fun bits _ => ?_
      split_ifs with hbits
      · simp only [Set.mem_ofPred_eq] at hbits
        by_cases hall : bits = fun _ => true
        · subst hall
          exfalso
          have hle_tot : (denseTwoRoundSentCard f k ε (sampledSublist order (fun _ => true))
              (machineSublist order a₀) : ℝ) ≤ 3 * (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
            unfold denseTwoRoundSentCard
            rw [Nat.cast_sum]
            have h1 : ∑ idx : Fin L,
                ((roundStageCentralInput f k
                  (guessThreshold (maxSingletonVal f (sampledSublist order (fun _ => true)))
                    k ε (idx.1 + 1)) ∅
                  (sampledSublist order (fun _ => true)) (machineSublist order a₀)).length : ℝ) ≤
                ∑ _idx : Fin L, Real.sqrt ((n : ℝ) * (k : ℝ)) := by
              refine Finset.sum_le_sum fun idx _ => ?_
              have htail := stage_memory_tail (m := m) hf (k := k)
                (τ := guessThreshold (maxSingletonVal f (sampledSublist order (fun _ => true)))
                  k ε (idx.1 + 1))
                (G := ∅) horder (Or.inl rfl) a₀
              by_contra hgt; push Not at hgt
              have hprob1 : samplePMF n k (fun _ => true) = 1 := by
                rw [samplePMF_eq, bernPiPMF_apply]
                exact Finset.prod_eq_one fun i _ => by rw [coinPMF_true, hp1]; rfl
              have hge1 : 1 ≤ ((samplePMF n k).toOuterMeasure
                  {b | Real.sqrt ((n : ℝ) * (k : ℝ)) <
                    ((roundStageCentralInput f k
                      (guessThreshold (maxSingletonVal f (sampledSublist order (fun _ => true)))
                        k ε (idx.1 + 1)) ∅
                      (sampledSublist order b) (machineSublist order a₀)).length : ℝ)}).toReal := by
                rw [toOuterMeasure_apply_toReal]
                have hsingle := Finset.single_le_sum (f := fun b : Fin n → Bool =>
                    @ite _ (b ∈ {b : Fin n → Bool | Real.sqrt ((n : ℝ) * (k : ℝ)) <
                      ((roundStageCentralInput f k
                        (guessThreshold (maxSingletonVal f (sampledSublist order (fun _ => true)))
                          k ε (idx.1 + 1)) ∅
                        (sampledSublist order b) (machineSublist order a₀)).length : ℝ)})
                      (Classical.propDecidable _) ((samplePMF n k b).toReal) 0)
                  (fun b _ => by split_ifs <;> positivity) (Finset.mem_univ (fun _ => true))
                have hmem : (fun _ : Fin n => true) ∈ {b : Fin n → Bool |
                    Real.sqrt ((n : ℝ) * (k : ℝ)) <
                      ((roundStageCentralInput f k
                        (guessThreshold (maxSingletonVal f (sampledSublist order (fun _ => true)))
                          k ε (idx.1 + 1)) ∅
                        (sampledSublist order b) (machineSublist order a₀)).length : ℝ)} := hgt
                rw [ite_eq_left hmem, hprob1, ENNReal.toReal_one] at hsingle
                exact hsingle
              have hexp_lt : Real.exp (-((2 - Real.log 2) * (k : ℝ))) < 1 := by
                rw [Real.exp_lt_one_iff]
                have hlog2 : Real.log 2 < 2 := by
                  have h2e : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
                  calc Real.log 2 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h2e
                    _ = 2 := Real.log_exp 2
                have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
                nlinarith
              linarith
            refine h1.trans ?_
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hnn : 0 ≤ (L : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) := by positivity
            linarith
          linarith
        · have hex : ∃ i : Fin n, bits i = false := by
            by_contra h; push Not at h; apply hall; ext i
            cases hbi : bits i
            · exact absurd hbi (h i)
            · rfl
          obtain ⟨i, hi⟩ := hex
          have hpmf0 : samplePMF n k bits = 0 := by
            rw [samplePMF_eq, bernPiPMF_apply]
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            rw [hi, coinPMF_false, hp1]; simp
          simp [hpmf0]
      · rfl
    rw [hzero]
    positivity

end Papers.arxiv_1810_01489
