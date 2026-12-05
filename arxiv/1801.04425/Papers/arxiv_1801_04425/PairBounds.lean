module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K. Ayad, Panagiotis
   Charalampopoulos, Costas S. Iliopoulos, Solon P. Pissis, "Longest Common Prefixes with
   $k$-Errors and Applications", arXiv:1801.04425, https://arxiv.org/abs/1801.04425. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_1801_04425.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise Tail Bounds for `k`-Error Longest Common Prefixes

This module establishes the random string probability space (`uniformStringPMF`), the exact
acyclic equality-constraint counting lemma (`card_acyclic_eq_constraints`), and Claim 1 of
Section 3.1 (`main.tex:296-302`) together with its Levenshtein edit-distance extension
(`main.tex:409`) and independent two-string counterparts for Sections 5 and 6 of Ayad,
Charalampopoulos, Iliopoulos, and Pissis (`arXiv:1801.04425`).

## Main definitions

* `uniformStringPMF`, `toWord`, `stringProb`, `stringExpect`: uniform i.i.d. random string model
  over `Fin σ`.
* `maxLcpHamming`, `maxLcpEdit`: maximal pairwise `k`-error LCP random variable `Y`.
* `longPairsHamming`, `longPairsEdit`: number of suffix pairs with `k`-error LCP at least `m`.

## Main results

* `card_acyclic_eq_constraints`, `stringProb_acyclic_eq_constraints`: exact counting of
  strings satisfying acyclic equality constraints on overlapping suffixes.
* `prob_lcpHamming_ge_le`: Claim 1 under Hamming distance (`main.tex:296-302`).
* `prob_lcpEdit_ge_le`: Claim 1 under Levenshtein edit distance (`main.tex:409`).
* `prob_lcpHamming_indep_ge_le`, `prob_lcpEdit_indep_ge_le`: independent two-string bounds for
  Sections 5 and 6.
-/

public section

namespace Papers.arxiv_1801_04425

open Cslib.Algorithms.Lean.EditDistance
open Cslib.Probability

section Model

/-- Uniform i.i.d. distribution on strings of length `n` over `Fin σ` (`main.tex:145`). -/
@[expose] noncomputable def uniformStringPMF (σ n : ℕ) [NeZero σ] : PMF (Fin n → Fin σ) :=
  Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Fin σ)) n

/-- Convert a length-`n` character array `Fin n → Fin σ` to a list of length `n`. -/
@[expose] def toWord {σ n : ℕ} (x : Fin n → Fin σ) : List (Fin σ) :=
  List.ofFn x

@[simp] theorem length_toWord {σ n : ℕ} (x : Fin n → Fin σ) : (toWord x).length = n :=
  List.length_ofFn

theorem getElem_toWord {σ n : ℕ} (x : Fin n → Fin σ) {i : ℕ} (hi : i < (toWord x).length) :
    (toWord x)[i]'hi = x ⟨i, by simpa using hi⟩ := by
  simp [toWord]

/-- Probability of an event under `uniformStringPMF σ n`. -/
@[expose] noncomputable def stringProb (σ n : ℕ) [NeZero σ]
    (E : (Fin n → Fin σ) → Prop) : ℝ :=
  ((uniformStringPMF σ n).toOuterMeasure {x | E x}).toReal

/-- Expectation of a real-valued random variable under `uniformStringPMF σ n`. -/
@[expose] noncomputable def stringExpect (σ n : ℕ) [NeZero σ]
    (f : (Fin n → Fin σ) → ℝ) : ℝ :=
  ∑ x : Fin n → Fin σ, ((uniformStringPMF σ n) x).toReal * f x

/-- `uniformStringPMF` agrees with `PMF.uniformOfFintype (Fin n → Fin σ)`. -/
theorem uniformStringPMF_eq_uniform (σ n : ℕ) [NeZero σ] :
    uniformStringPMF σ n = PMF.uniformOfFintype (Fin n → Fin σ) :=
  Cslib.Probability.PMF.iid_uniformOfFintype (α := Fin σ) n

/-- `stringProb` equals the fraction of strings satisfying `E`. -/
theorem stringProb_eq_card_div (σ n : ℕ) [NeZero σ]
    (E : (Fin n → Fin σ) → Prop) [DecidablePred E] :
    stringProb σ n E = ((Finset.univ.filter E).card : ℝ) / ((σ : ℝ) ^ n) := by
  rw [stringProb, uniformStringPMF_eq_uniform,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- `stringProb` is always nonnegative. -/
theorem stringProb_nonneg (σ n : ℕ) [NeZero σ]
    (E : (Fin n → Fin σ) → Prop) :
    0 ≤ stringProb σ n E := by
  classical
  rw [stringProb_eq_card_div]
  positivity

/-- `stringProb` is at most `1`. -/
theorem stringProb_le_one (σ n : ℕ) [NeZero σ]
    (E : (Fin n → Fin σ) → Prop) :
    stringProb σ n E ≤ 1 := by
  classical
  rw [stringProb_eq_card_div]
  have hcard : (Finset.univ.filter E).card ≤ σ ^ n := by
    calc
      (Finset.univ.filter E).card ≤ (Finset.univ : Finset (Fin n → Fin σ)).card :=
        Finset.card_filter_le _ _
      _ = σ ^ n := by simp
  have hpos : (0 : ℝ) < (σ : ℝ) ^ n := by
    have : 0 < σ := NeZero.pos σ
    positivity
  rw [div_le_one hpos]
  exact_mod_cast hcard

/-- Monotonicity of `stringProb` under event implication. -/
theorem stringProb_mono {σ n : ℕ} [NeZero σ]
    {E₁ E₂ : (Fin n → Fin σ) → Prop}
    (h : ∀ x, E₁ x → E₂ x) :
    stringProb σ n E₁ ≤ stringProb σ n E₂ := by
  classical
  rw [stringProb_eq_card_div, stringProb_eq_card_div]
  gcongr
  exact h _

/-- Finite union bound for `stringProb`. -/
theorem stringProb_exists_le_sum {σ n : ℕ} [NeZero σ] {ι : Type*}
    (S : Finset ι) (P : ι → (Fin n → Fin σ) → Prop) :
    stringProb σ n (fun x => ∃ a ∈ S, P a x) ≤ ∑ a ∈ S, stringProb σ n (P a) := by
  classical
  simp only [stringProb_eq_card_div, ← Finset.sum_div]
  gcongr
  norm_cast
  calc
    (Finset.univ.filter fun x => ∃ a ∈ S, P a x).card
        ≤ (S.biUnion fun a => Finset.univ.filter (P a)).card := by
      refine Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨a, ha, hPa⟩ := hx
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPa⟩⟩
    _ ≤ ∑ a ∈ S, (Finset.univ.filter (P a)).card := Finset.card_biUnion_le

/-- `stringExpect` equals the average over all `σ ^ n` strings. -/
theorem stringExpect_eq_sum_div (σ n : ℕ) [NeZero σ] (f : (Fin n → Fin σ) → ℝ) :
    stringExpect σ n f = (∑ x : Fin n → Fin σ, f x) / ((σ : ℝ) ^ n) := by
  rw [stringExpect, uniformStringPMF_eq_uniform]
  have hpt : ∀ x : Fin n → Fin σ,
      ((PMF.uniformOfFintype (Fin n → Fin σ)) x).toReal = ((σ : ℝ) ^ n)⁻¹ := by
    intro x
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
    simp
  simp only [hpt, inv_mul_eq_div, ← Finset.sum_div]

/-- Monotonicity of `stringExpect`. -/
theorem stringExpect_mono {σ n : ℕ} [NeZero σ] {f g : (Fin n → Fin σ) → ℝ}
    (h : ∀ x, f x ≤ g x) : stringExpect σ n f ≤ stringExpect σ n g := by
  rw [stringExpect_eq_sum_div, stringExpect_eq_sum_div]
  gcongr with x _
  exact h x

/-- Linearity of `stringExpect` for finite sums of indicators. -/
theorem stringExpect_sum_indicators {σ n : ℕ} [NeZero σ] {ι : Type*}
    (S : Finset ι) (P : ι → (Fin n → Fin σ) → Prop) [∀ a, DecidablePred (P a)] :
    stringExpect σ n (fun x => ((S.filter fun a => P a x).card : ℝ)) =
      ∑ a ∈ S, stringProb σ n (P a) := by
  rw [stringExpect_eq_sum_div]
  simp only [stringProb_eq_card_div, ← Finset.sum_div]
  congr 1
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]

/-- Tail-sum formula for a bounded `ℕ`-valued random variable:
`E[Y] = ∑_{m=1}^{M} Pr(Y ≥ m)` whenever `Y x ≤ M` for all `x` (`main.tex:308`). -/
theorem stringExpect_nat_eq_sum_prob {σ n M : ℕ} [NeZero σ]
    (Y : (Fin n → Fin σ) → ℕ) (hY : ∀ x, Y x ≤ M) :
    stringExpect σ n (fun x => (Y x : ℝ)) =
      ∑ m ∈ Finset.Icc 1 M, stringProb σ n (fun x => m ≤ Y x) := by
  have hcard : ∀ x, Y x = ((Finset.Icc 1 M).filter fun m => m ≤ Y x).card := by
    intro x
    have hfilt : (Finset.Icc 1 M).filter (fun m => m ≤ Y x) = Finset.Icc 1 (Y x) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := hY x
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  have hfun : (fun x => (Y x : ℝ)) =
      (fun x => (((Finset.Icc 1 M).filter fun m => m ≤ Y x).card : ℝ)) := by
    ext x
    exact congrArg Nat.cast (hcard x)
  rw [hfun]
  exact stringExpect_sum_indicators (Finset.Icc 1 M) (fun m x => m ≤ Y x)

/-- Maximal pairwise Hamming `k`-error LCP random variable `Y = max_{0 ≤ i < j < n} lcp_k(x_i, x_j)`
(`main.tex:294`). -/
@[expose] def maxLcpHamming {σ n : ℕ} (k : ℕ) (x : Fin n → Fin σ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter fun p => p.1 < p.2).sup
    fun p => lcpHamming k ((toWord x).drop p.1) ((toWord x).drop p.2)

/-- Maximal pairwise edit `k`-error LCP random variable
`Y^{edit} = max_{j ∉ S_{i,k}} lcp_k^{edit}(x_i, x_j)` (`main.tex:407-409`). -/
@[expose] def maxLcpEdit {σ n : ℕ} (k : ℕ) (x : Fin n → Fin σ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter fun p => ¬ exclWindow p.1 k p.2).sup
    fun p => lcpEdit k ((toWord x).drop p.1) ((toWord x).drop p.2)

/-- Number of suffix pairs `(i, j)` (`0 ≤ i < j < n`) with Hamming `k`-error LCP at least `m`
(`main.tex:287, 336-339`). -/
@[expose] def longPairsHamming {σ n : ℕ} (k m : ℕ) (x : Fin n → Fin σ) : ℕ :=
  (((Finset.range n ×ˢ Finset.range n).filter fun p => p.1 < p.2).filter fun p =>
    m ≤ lcpHamming k ((toWord x).drop p.1) ((toWord x).drop p.2)).card

/-- Number of non-window suffix pairs `(i, j)` (`j ∉ S_{i,k}`) with edit `k`-error LCP at least
`m` (`main.tex:407-409`). -/
@[expose] def longPairsEdit {σ n : ℕ} (k m : ℕ) (x : Fin n → Fin σ) : ℕ :=
  (((Finset.range n ×ˢ Finset.range n).filter fun p => ¬ exclWindow p.1 k p.2).filter fun p =>
    m ≤ lcpEdit k ((toWord x).drop p.1) ((toWord x).drop p.2)).card

end Model

section AcyclicConstraints

/-- Exact counting lemma for acyclic index-equality constraints on `Fin n → Fin σ`:
if `E` is a list of pairs `(a, b)` with `a.val < b.val` and pairwise distinct second coordinates
`b`, then the number of strings `x : Fin n → Fin σ` satisfying `x a = x b` for all `(a, b) ∈ E`
is exactly `σ ^ (n - E.length)`. -/
theorem card_acyclic_eq_constraints {σ n : ℕ} (E : List (Fin n × Fin n))
    (hlt : ∀ p ∈ E, p.1.val < p.2.val)
    (hnd : (E.map Prod.snd).Nodup) :
    (Finset.univ.filter fun x : Fin n → Fin σ => ∀ p ∈ E, x p.1 = x p.2).card * σ ^ E.length =
      σ ^ n := by
  induction hn : E.length generalizing E with
  | zero =>
    have hE : E = [] := List.eq_nil_of_length_eq_zero hn
    subst hE
    simp
  | succ r ih =>
    have hne : E.toFinset.Nonempty := by
      cases E with
      | nil => simp at hn
      | cons p _ => exact ⟨p, by simp⟩
    obtain ⟨pMax, hpMax_fin, hpMax_ge⟩ :=
      Finset.exists_max_image E.toFinset (fun p => p.2.val) hne
    have hpMax : pMax ∈ E := List.mem_toFinset.mp hpMax_fin
    have hE_nd : E.Nodup := List.Nodup.of_map Prod.snd hnd
    set E' := E.erase pMax
    have hlen' : E'.length = r := by
      rw [List.length_erase_of_mem hpMax, hn]
      omega
    have hlt' : ∀ p ∈ E', p.1.val < p.2.val :=
      fun p hp => hlt p (List.mem_of_mem_erase hp)
    have hnd' : (E'.map Prod.snd).Nodup :=
      hnd.sublist (List.erase_sublist.map Prod.snd)
    have hnot_mem_E' : ∀ p ∈ E', p.1 ≠ pMax.2 ∧ p.2 ≠ pMax.2 := by
      intro p hp
      have hpE : p ∈ E := List.mem_of_mem_erase hp
      have hb_ne : p.2 ≠ pMax.2 := by
        intro hb_eq
        have hperm := List.perm_cons_erase hpMax
        have hmap_nd : (pMax.2 :: E'.map Prod.snd).Nodup :=
          (hperm.map Prod.snd).nodup_iff.mp hnd
        rw [List.nodup_cons] at hmap_nd
        exact hmap_nd.1 (hb_eq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hb_le : p.2.val ≤ pMax.2.val := hpMax_ge p (List.mem_toFinset.mpr hpE)
      have hb_lt : p.2.val < pMax.2.val := Nat.lt_of_le_of_ne hb_le (fun h => hb_ne (Fin.ext h))
      have ha_lt : p.1.val < pMax.2.val := (hlt p hpE).trans hb_lt
      exact ⟨fun h => by rw [h] at ha_lt; exact Nat.lt_irrefl _ ha_lt, hb_ne⟩
    have ha_ne_b : pMax.1 ≠ pMax.2 := fun h => by
      have := hlt pMax hpMax
      rw [h] at this
      exact Nat.lt_irrefl _ this
    let S_all := Finset.univ.filter fun x : Fin n → Fin σ => ∀ p ∈ E, x p.1 = x p.2
    let S_rest := Finset.univ.filter fun x : Fin n → Fin σ => ∀ p ∈ E', x p.1 = x p.2
    have hcard_step : S_all.card * σ = S_rest.card := by
      have hcard_prod : (S_all ×ˢ (Finset.univ : Finset (Fin σ))).card = S_all.card * σ := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      rw [← hcard_prod]
      refine Finset.card_bij (fun xc _ => Function.update xc.1 pMax.2 xc.2) ?_ ?_ ?_
      · rintro ⟨x, c⟩ hxc
        simp only [Finset.mem_product, Finset.mem_univ, and_true, S_all, Finset.mem_filter,
          true_and] at hxc
        simp only [S_rest, Finset.mem_filter, Finset.mem_univ, true_and]
        intro p hp
        obtain ⟨h1, h2⟩ := hnot_mem_E' p hp
        rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hxc p (List.mem_of_mem_erase hp)
      · rintro ⟨x₁, c₁⟩ hx₁ ⟨x₂, c₂⟩ hx₂ hEq
        simp only [Finset.mem_product, Finset.mem_univ, and_true, S_all, Finset.mem_filter,
          true_and] at hx₁ hx₂
        have hc : c₁ = c₂ := by
          have := congrFun hEq pMax.2
          simpa using this
        have hx : x₁ = x₂ := by
          funext t
          by_cases ht : t = pMax.2
          · subst ht
            rw [← hx₁ pMax hpMax, ← hx₂ pMax hpMax]
            have := congrFun hEq pMax.1
            simpa [Function.update_of_ne ha_ne_b] using this
          · have := congrFun hEq t
            simpa [Function.update_of_ne ht] using this
        exact Prod.ext hx hc
      · intro y hy
        simp only [S_rest, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨(Function.update y pMax.2 (y pMax.1), y pMax.2), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_univ, and_true, S_all, Finset.mem_filter,
            true_and]
          intro p hp
          by_cases hpEq : p = pMax
          · subst hpEq
            simp [Function.update_of_ne ha_ne_b]
          · have hp' : p ∈ E' := (List.mem_erase_of_ne hpEq).mpr hp
            obtain ⟨h1, h2⟩ := hnot_mem_E' p hp'
            rw [Function.update_of_ne h1, Function.update_of_ne h2]
            exact hy p hp'
        · funext t
          by_cases ht : t = pMax.2
          · subst ht; simp
          · simp [Function.update_of_ne ht]
    have hih := ih E' hlt' hnd' hlen'
    have hpow : σ ^ (r + 1) = σ * σ ^ r := by ring
    calc
      S_all.card * σ ^ (r + 1) = (S_all.card * σ) * σ ^ r := by rw [hpow]; ring
      _ = S_rest.card * σ ^ r := by rw [hcard_step]
      _ = σ ^ n := by simpa [S_rest, hlen'] using hih

/-- Probabilistic form of `card_acyclic_eq_constraints`: any list of `r` acyclic index-equality
constraints holds with probability `1 / σ ^ r`. -/
theorem stringProb_acyclic_eq_constraints {σ n : ℕ} [NeZero σ]
    (E : List (Fin n × Fin n))
    (hlt : ∀ p ∈ E, p.1.val < p.2.val)
    (hnd : (E.map Prod.snd).Nodup) :
    stringProb σ n (fun x => ∀ p ∈ E, x p.1 = x p.2) = 1 / ((σ : ℝ) ^ E.length) := by
  rw [stringProb_eq_card_div]
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast NeZero.pos σ
  have hcnt := card_acyclic_eq_constraints (σ := σ) E hlt hnd
  have hcntR : ((Finset.univ.filter fun x : Fin n → Fin σ =>
      ∀ p ∈ E, x p.1 = x p.2).card : ℝ) * (σ : ℝ) ^ E.length = (σ : ℝ) ^ n := by
    exact_mod_cast hcnt
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith

end AcyclicConstraints

section ClaimOneHamming

/-- Claim 1 under Hamming distance (`main.tex:296-302`): for `0 ≤ i < j < n` and `m ≥ k`,
`Pr(lcp_k(x_i, x_j) ≥ m) ≤ C(m, k) / σ^(m - k)`. -/
theorem prob_lcpHamming_ge_le {σ n k m i j : ℕ} [NeZero σ]
    (hij : i < j) (hjn : j < n) (hkm : k ≤ m) :
    stringProb σ n (fun x => m ≤ lcpHamming k ((toWord x).drop i) ((toWord x).drop j)) ≤
      (m.choose k : ℝ) / ((σ : ℝ) ^ (m - k)) := by
  by_cases hjm : j + m ≤ n
  · let P (S : Finset (Fin m)) (x : Fin n → Fin σ) : Prop :=
      ∀ t : Fin m, t ∉ S →
        x ⟨i + t.val, by omega⟩ = x ⟨j + t.val, by omega⟩
    have himp : ∀ x : Fin n → Fin σ,
        m ≤ lcpHamming k ((toWord x).drop i) ((toWord x).drop j) →
        ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, P S x := by
      intro x hx
      rw [le_lcpHamming_iff] at hx
      let D : Finset (Fin m) :=
        Finset.univ.filter fun t : Fin m =>
          x ⟨i + t.val, by omega⟩ ≠ x ⟨j + t.val, by omega⟩
      have hD_card : D.card ≤ k := by
        have hlen1 : ((toWord x).drop i |>.take m).length = m := by
          rw [List.length_take, List.length_drop, length_toWord]; omega
        have hlen2 : ((toWord x).drop j |>.take m).length = m := by
          rw [List.length_take, List.length_drop, length_toWord]; omega
        have hlen_eq : ((toWord x).drop i |>.take m).length =
            ((toWord x).drop j |>.take m).length := by rw [hlen1, hlen2]
        have hpc := hammingPrefixCount_eq_card (x := ((toWord x).drop i).take m)
          (y := ((toWord x).drop j).take m) hlen_eq
        have hDeq : D.card = (Finset.univ.filter fun t : Fin ((toWord x).drop i |>.take m).length =>
            ((toWord x).drop i |>.take m)[t.val] ≠
              ((toWord x).drop j |>.take m)[t.val]'(hlen_eq ▸ t.isLt)).card := by
          refine Finset.card_bij (fun t _ => ⟨t.val, by omega⟩) ?_ ?_ ?_
          · intro t ht
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            simpa [toWord] using ht
          · intro t₁ _ t₂ _ hEq
            exact Fin.ext (by simpa using congrArg Fin.val hEq)
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            refine ⟨⟨t.val, by omega⟩, ?_, by ext; rfl⟩
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [toWord] using ht
        omega
      obtain ⟨S, hDS, hScard⟩ := Finset.exists_superset_card_eq (s := D) (n := k)
        hD_card (by simpa using hkm)
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, fun t ht => ?_⟩
      by_contra hne
      exact ht (hDS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    have hprob_S : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        stringProb σ n (P S) = 1 / ((σ : ℝ) ^ (m - k)) := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      let T : Finset (Fin m) := Finset.univ \ S
      have hTcard : T.card = m - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          hScard]
      let E : List (Fin n × Fin n) :=
        T.toList.map fun t => (⟨i + t.val, by omega⟩, ⟨j + t.val, by omega⟩)
      have hElen : E.length = m - k := by
        simp [E, Finset.length_toList, hTcard]
      have hElt : ∀ p ∈ E, p.1.val < p.2.val := by
        intro p hp
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
        dsimp; omega
      have hEnd : (E.map Prod.snd).Nodup := by
        rw [List.map_map]
        refine (Finset.nodup_toList T).map ?_
        intro t₁ t₂ hEq
        have hv : j + t₁.val = j + t₂.val := congrArg Fin.val hEq
        exact Fin.ext (by omega)
      have hequiv : ∀ x : Fin n → Fin σ, P S x ↔ ∀ p ∈ E, x p.1 = x p.2 := by
        intro x
        constructor
        · intro hP p hp
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
          have htT : t ∈ T := Finset.mem_toList.mp ht
          exact hP t (Finset.mem_sdiff.mp htT).2
        · intro hE t ht
          have htT : t ∈ T.toList :=
            Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩)
          exact hE _ (List.mem_map.mpr ⟨t, htT, rfl⟩)
      have heq_prob : stringProb σ n (P S) = stringProb σ n (fun x => ∀ p ∈ E, x p.1 = x p.2) := by
        simp only [stringProb_eq_card_div]
        congr 3
        ext x
        simp [hequiv x]
      rw [heq_prob, stringProb_acyclic_eq_constraints E hElt hEnd, hElen]
    calc
      stringProb σ n (fun x => m ≤ lcpHamming k ((toWord x).drop i) ((toWord x).drop j))
          ≤ stringProb σ n (fun x => ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, P S x) :=
        stringProb_mono himp
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, stringProb σ n (P S) :=
        stringProb_exists_le_sum _ P
      _ = ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (1 / ((σ : ℝ) ^ (m - k))) :=
        Finset.sum_congr rfl hprob_S
      _ = (m.choose k : ℝ) / ((σ : ℝ) ^ (m - k)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one_div]
  · have hempty : ∀ x : Fin n → Fin σ,
        ¬ (m ≤ lcpHamming k ((toWord x).drop i) ((toWord x).drop j)) := by
      intro x hx
      have hle := lcpHamming_le_min_length k ((toWord x).drop i) ((toWord x).drop j)
      simp only [List.length_drop, length_toWord] at hle
      omega
    have hzero : stringProb σ n
        (fun x => m ≤ lcpHamming k ((toWord x).drop i) ((toWord x).drop j)) = 0 := by
      rw [stringProb_eq_card_div]
      have hfilt : (Finset.univ.filter fun x : Fin n → Fin σ =>
          m ≤ lcpHamming k ((toWord x).drop i) ((toWord x).drop j)) = ∅ := by
        ext x
        simp [hempty x]
      rw [hfilt]
      simp
    rw [hzero]
    positivity

end ClaimOneHamming

section ClaimOneEdit

/-- Alignment tag for the edit-distance union bound (`main.tex:409`). -/
private inductive AlignTag where
  | matchOp
  | delOp
  | subOp
  | insOp
  deriving DecidableEq

private def AlignTag.srcStep : AlignTag → ℕ
  | .insOp => 0
  | _ => 1

private def AlignTag.tgtStep : AlignTag → ℕ
  | .delOp => 0
  | _ => 1

private def AlignTag.isEdit : AlignTag → Bool
  | .matchOp => false
  | _ => true

private def alignMatchPairs : List AlignTag → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | .matchOp :: ts, a, b => (a, b) :: alignMatchPairs ts (a + 1) (b + 1)
  | .delOp :: ts, a, b => alignMatchPairs ts (a + 1) b
  | .subOp :: ts, a, b => alignMatchPairs ts (a + 1) (b + 1)
  | .insOp :: ts, a, b => alignMatchPairs ts a (b + 1)

private def alignSrcLen (ts : List AlignTag) : ℕ := (ts.map AlignTag.srcStep).sum
private def alignTgtLen (ts : List AlignTag) : ℕ := (ts.map AlignTag.tgtStep).sum
private def alignEditCount : List AlignTag → ℕ
  | [] => 0
  | .matchOp :: ts => alignEditCount ts
  | _ :: ts => alignEditCount ts + 1

private def alignInsCount : List AlignTag → ℕ
  | [] => 0
  | .insOp :: ts => alignInsCount ts + 1
  | _ :: ts => alignInsCount ts

private theorem alignEditCount_eq_countP (ts : List AlignTag) :
    alignEditCount ts = ts.countP AlignTag.isEdit := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [alignEditCount, AlignTag.isEdit, List.countP_cons, ih]

private theorem alignInsCount_eq_count (ts : List AlignTag) :
    alignInsCount ts = ts.count .insOp := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [alignInsCount, ih]

private theorem length_alignMatchPairs (ts : List AlignTag) (a b : ℕ) :
    (alignMatchPairs ts a b).length + alignEditCount ts = ts.length := by
  induction ts generalizing a b with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | matchOp =>
      have := ih (a + 1) (b + 1)
      simp only [alignMatchPairs, List.length_cons, alignEditCount]; omega
    | delOp =>
      have := ih (a + 1) b
      simp only [alignMatchPairs, List.length_cons, alignEditCount]; omega
    | subOp =>
      have := ih (a + 1) (b + 1)
      simp only [alignMatchPairs, List.length_cons, alignEditCount]; omega
    | insOp =>
      have := ih a (b + 1)
      simp only [alignMatchPairs, List.length_cons, alignEditCount]; omega

private theorem alignSrcLen_add_ins (ts : List AlignTag) :
    alignSrcLen ts + alignInsCount ts = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp only [alignSrcLen, alignInsCount, AlignTag.srcStep, List.map_cons,
      List.sum_cons, List.length_cons] at ih ⊢ <;> omega

private theorem alignInsCount_le_alignEditCount (ts : List AlignTag) :
    alignInsCount ts ≤ alignEditCount ts := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih => cases t <;> simp only [alignInsCount, alignEditCount] <;> omega

private theorem alignMatchPairs_bounds (ts : List AlignTag) (a b : ℕ) :
    ∀ p ∈ alignMatchPairs ts a b,
      a ≤ p.1 ∧ p.1 < a + alignSrcLen ts ∧
      b ≤ p.2 ∧ p.2 < b + alignTgtLen ts ∧
      p.1 + b ≤ p.2 + a + alignEditCount ts ∧
      p.2 + a ≤ p.1 + b + alignEditCount ts := by
  induction ts generalizing a b with
  | nil => simp [alignMatchPairs]
  | cons t ts ih =>
    intro p hp
    cases t with
    | matchOp =>
      simp only [alignMatchPairs, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · simp only [alignSrcLen, alignTgtLen, alignEditCount, List.map_cons, List.sum_cons,
          AlignTag.srcStep, AlignTag.tgtStep]
        omega
      · have h := ih (a + 1) (b + 1) p hp'
        simp only [alignSrcLen, alignTgtLen, alignEditCount, List.map_cons, List.sum_cons,
          AlignTag.srcStep, AlignTag.tgtStep] at h ⊢
        omega
    | delOp =>
      have h := ih (a + 1) b p hp
      simp only [alignSrcLen, alignTgtLen, alignEditCount, List.map_cons, List.sum_cons,
        AlignTag.srcStep, AlignTag.tgtStep] at h ⊢
      omega
    | subOp =>
      have h := ih (a + 1) (b + 1) p hp
      simp only [alignSrcLen, alignTgtLen, alignEditCount, List.map_cons, List.sum_cons,
        AlignTag.srcStep, AlignTag.tgtStep] at h ⊢
      omega
    | insOp =>
      have h := ih a (b + 1) p hp
      simp only [alignSrcLen, alignTgtLen, alignEditCount, List.map_cons, List.sum_cons,
        AlignTag.srcStep, AlignTag.tgtStep] at h ⊢
      omega

private theorem alignMatchPairs_nodup (ts : List AlignTag) (a b : ℕ) :
    ((alignMatchPairs ts a b).map Prod.fst).Nodup ∧
      ((alignMatchPairs ts a b).map Prod.snd).Nodup := by
  induction ts generalizing a b with
  | nil => simp [alignMatchPairs]
  | cons t ts ih =>
    cases t with
    | matchOp =>
      have h := ih (a + 1) (b + 1)
      have hb := alignMatchPairs_bounds ts (a + 1) (b + 1)
      simp only [alignMatchPairs, List.map_cons, List.nodup_cons]
      refine ⟨⟨fun hm => ?_, h.1⟩, ⟨fun hm => ?_, h.2⟩⟩
      · obtain ⟨p, hp, hp1⟩ := List.mem_map.mp hm
        have := (hb p hp).1
        omega
      · obtain ⟨p, hp, hp2⟩ := List.mem_map.mp hm
        have := (hb p hp).2.2.1
        omega
    | delOp => exact ih (a + 1) b
    | subOp => exact ih (a + 1) (b + 1)
    | insOp => exact ih a (b + 1)

private def editScriptToTags {α : Type*} [DecidableEq α] : EditScript α → List AlignTag
  | [] => []
  | .del _ :: s => .delOp :: editScriptToTags s
  | .ins _ :: s => .insOp :: editScriptToTags s
  | .sub a b :: s => (if a = b then .matchOp else .subOp) :: editScriptToTags s

private theorem editScriptToTags_spec {α : Type*} [DecidableEq α] (s : EditScript α) :
    alignSrcLen (editScriptToTags s) = (EditScript.src s).length ∧
      alignTgtLen (editScriptToTags s) = (EditScript.tgt s).length ∧
      alignEditCount (editScriptToTags s) = EditScript.cost Costs.unit s := by
  induction s with
  | nil =>
    simp [editScriptToTags, alignSrcLen, alignTgtLen, alignEditCount,
      EditScript.src_nil, EditScript.tgt_nil, EditScript.cost_nil]
  | cons o s ih =>
    cases o with
    | del a =>
      simp only [editScriptToTags, alignSrcLen, alignTgtLen, alignEditCount,
        EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
        EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_del, AlignTag.srcStep, AlignTag.tgtStep,
        List.map_cons, List.sum_cons, List.length_append, List.length_singleton,
        List.length_nil] at ih ⊢
      omega
    | ins b =>
      simp only [editScriptToTags, alignSrcLen, alignTgtLen, alignEditCount,
        EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
        EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_ins, AlignTag.srcStep, AlignTag.tgtStep,
        List.map_cons, List.sum_cons, List.length_append, List.length_singleton,
        List.length_nil] at ih ⊢
      omega
    | sub a b =>
      by_cases hab : a = b
      · subst hab
        simp only [editScriptToTags, ↓reduceIte, alignSrcLen, alignTgtLen, alignEditCount,
          EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
          EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_sub, AlignTag.srcStep, AlignTag.tgtStep,
          List.map_cons, List.sum_cons, List.length_append, List.length_singleton] at ih ⊢
        omega
      · simp only [editScriptToTags, hab, ↓reduceIte, alignSrcLen, alignTgtLen, alignEditCount,
          EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
          EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_sub, AlignTag.srcStep, AlignTag.tgtStep,
          List.map_cons, List.sum_cons, List.length_append, List.length_singleton] at ih ⊢
        omega

private theorem editScriptToTags_match_eq {α : Type*} [DecidableEq α] (s : EditScript α)
    (a b : ℕ) (u v : List α)
    (hu : u.drop a = EditScript.src s) (hv : v.drop b = EditScript.tgt s) :
    ∀ p ∈ alignMatchPairs (editScriptToTags s) a b,
      u[p.1]? = v[p.2]? := by
  induction s generalizing a b with
  | nil => simp [editScriptToTags, alignMatchPairs]
  | cons o s ih =>
    cases o with
    | del c =>
      rw [EditScript.src_cons, EditOp.src, List.singleton_append] at hu
      rw [EditScript.tgt_cons, EditOp.tgt, List.nil_append] at hv
      have hu' : u.drop (a + 1) = EditScript.src s := by
        have := congrArg List.tail hu
        simpa [List.tail_drop] using this
      exact ih (a + 1) b hu' hv
    | ins c =>
      rw [EditScript.src_cons, EditOp.src, List.nil_append] at hu
      rw [EditScript.tgt_cons, EditOp.tgt, List.singleton_append] at hv
      have hv' : v.drop (b + 1) = EditScript.tgt s := by
        have := congrArg List.tail hv
        simpa [List.tail_drop] using this
      exact ih a (b + 1) hu hv'
    | sub c d =>
      rw [EditScript.src_cons, EditOp.src, List.singleton_append] at hu
      rw [EditScript.tgt_cons, EditOp.tgt, List.singleton_append] at hv
      have hu' : u.drop (a + 1) = EditScript.src s := by
        have := congrArg List.tail hu
        simpa [List.tail_drop] using this
      have hv' : v.drop (b + 1) = EditScript.tgt s := by
        have := congrArg List.tail hv
        simpa [List.tail_drop] using this
      by_cases hcd : c = d
      · subst hcd
        simp only [editScriptToTags, ↓reduceIte, alignMatchPairs, List.mem_cons]
        rintro p (rfl | hp')
        · have hua : u[a]? = some c := by
            have := congrArg List.head? hu
            simpa [List.head?_drop] using this
          have hvb : v[b]? = some c := by
            have := congrArg List.head? hv
            simpa [List.head?_drop] using this
          rw [hua, hvb]
        · exact ih (a + 1) (b + 1) hu' hv' p hp'
      · simp only [editScriptToTags, hcd, ↓reduceIte, alignMatchPairs]
        exact ih (a + 1) (b + 1) hu' hv'

private def padAlignTags : ℕ → List AlignTag → List AlignTag
  | 0, ts => ts
  | _ + 1, [] => []
  | d + 1, .matchOp :: ts => .subOp :: padAlignTags d ts
  | d + 1, t :: ts => t :: padAlignTags (d + 1) ts

private theorem padAlignTags_spec (d : ℕ) (ts : List AlignTag)
    (hd : d + alignEditCount ts ≤ ts.length) :
    (padAlignTags d ts).length = ts.length ∧
      alignSrcLen (padAlignTags d ts) = alignSrcLen ts ∧
      alignTgtLen (padAlignTags d ts) = alignTgtLen ts ∧
      alignInsCount (padAlignTags d ts) = alignInsCount ts ∧
      alignEditCount (padAlignTags d ts) = alignEditCount ts + d ∧
      ∀ a b p, p ∈ alignMatchPairs (padAlignTags d ts) a b → p ∈ alignMatchPairs ts a b := by
  induction ts generalizing d with
  | nil =>
    have hd0 : d = 0 := by simp [alignEditCount] at hd; omega
    subst hd0
    simp [padAlignTags]
  | cons t ts ih =>
    cases d with
    | zero => simp [padAlignTags]
    | succ d' =>
      cases t with
      | matchOp =>
        have h := ih d' (by simp only [alignEditCount, List.length_cons] at hd; omega)
        refine ⟨by simp [padAlignTags, h.1],
          by simpa [padAlignTags, alignSrcLen, AlignTag.srcStep] using h.2.1,
          by simpa [padAlignTags, alignTgtLen, AlignTag.tgtStep] using h.2.2.1,
          by simp [padAlignTags, alignInsCount, h.2.2.2.1],
          by have := h.2.2.2.2.1; simp only [padAlignTags, alignEditCount] at this ⊢; omega,
          fun a b p hp => List.mem_cons_of_mem _ (h.2.2.2.2.2 (a + 1) (b + 1) p hp)⟩
      | delOp =>
        have h := ih (d' + 1) (by simp only [alignEditCount, List.length_cons] at hd; omega)
        refine ⟨by simp [padAlignTags, h.1],
          by simpa [padAlignTags, alignSrcLen, AlignTag.srcStep] using h.2.1,
          by simpa [padAlignTags, alignTgtLen, AlignTag.tgtStep] using h.2.2.1,
          by simp [padAlignTags, alignInsCount, h.2.2.2.1],
          by have := h.2.2.2.2.1; simp only [padAlignTags, alignEditCount] at this ⊢; omega,
          fun a b p hp => h.2.2.2.2.2 (a + 1) b p hp⟩
      | subOp =>
        have h := ih (d' + 1) (by simp only [alignEditCount, List.length_cons] at hd; omega)
        refine ⟨by simp [padAlignTags, h.1],
          by simpa [padAlignTags, alignSrcLen, AlignTag.srcStep] using h.2.1,
          by simpa [padAlignTags, alignTgtLen, AlignTag.tgtStep] using h.2.2.1,
          by simp [padAlignTags, alignInsCount, h.2.2.2.1],
          by have := h.2.2.2.2.1; simp only [padAlignTags, alignEditCount] at this ⊢; omega,
          fun a b p hp => h.2.2.2.2.2 (a + 1) (b + 1) p hp⟩
      | insOp =>
        have h := ih (d' + 1) (by simp only [alignEditCount, List.length_cons] at hd; omega)
        refine ⟨by simp [padAlignTags, h.1],
          by simpa [padAlignTags, alignSrcLen, AlignTag.srcStep] using h.2.1,
          by simpa [padAlignTags, alignTgtLen, AlignTag.tgtStep] using h.2.2.1,
          by simp [padAlignTags, alignInsCount, h.2.2.2.1],
          by have := h.2.2.2.2.1; simp only [padAlignTags, alignEditCount] at this ⊢; omega,
          fun a b p hp => h.2.2.2.2.2 a (b + 1) p hp⟩

private theorem countP_ofFn_eq_card {α : Type*} {L : ℕ} (f : Fin L → α) (p : α → Bool) :
    (List.ofFn f).countP p = (Finset.univ.filter fun q : Fin L => p (f q) = true).card := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.ofFn_succ, List.countP_cons, ih (fun q : Fin L => f q.succ)]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    cases h : p (f 0) <;> simp [Nat.add_comm]

private theorem count_ofFn_eq_card {α : Type*} [DecidableEq α] {L : ℕ} (f : Fin L → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter fun q : Fin L => f q = a).card := by
  rw [List.count_eq_countP, countP_ofFn_eq_card]
  simp [beq_iff_eq]

/-- Finite set of alignment patterns of length `L` with `e` edits and `r` insertions. -/
private def alignPatternSet (L e r : ℕ) :
    Finset (Finset (Fin L) × Finset (Fin L) × Finset (Fin L)) :=
  ((Finset.univ : Finset (Fin L)).powersetCard e).biUnion fun E =>
    (E.powersetCard r).biUnion fun I =>
      ((E \ I).powerset).map ⟨fun D => (E, I, D), fun _ _ h => by simpa using h⟩

/-- Reconstruct an alignment tag list of length `L` from `(E, I, D)`. -/
private def decodeAlignPattern {L : ℕ}
    (pat : Finset (Fin L) × Finset (Fin L) × Finset (Fin L)) : List AlignTag :=
  List.ofFn fun q : Fin L =>
    if q ∈ pat.1 then
      if q ∈ pat.2.1 then .insOp
      else if q ∈ pat.2.2 then .delOp
      else .subOp
    else .matchOp

private theorem card_alignPatternSet_le (L e r : ℕ) :
    (alignPatternSet L e r).card ≤ L.choose e * e.choose r * 2 ^ (e - r) := by
  unfold alignPatternSet
  calc
    (((Finset.univ : Finset (Fin L)).powersetCard e).biUnion fun E =>
        (E.powersetCard r).biUnion fun I =>
          ((E \ I).powerset).map ⟨fun D => (E, I, D), fun _ _ h => by simpa using h⟩).card
        ≤ ∑ E ∈ (Finset.univ : Finset (Fin L)).powersetCard e,
            ((E.powersetCard r).biUnion fun I =>
              ((E \ I).powerset).map ⟨fun D => (E, I, D), fun _ _ h => by simpa using h⟩).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ E ∈ (Finset.univ : Finset (Fin L)).powersetCard e,
          ∑ I ∈ E.powersetCard r,
            (((E \ I).powerset).map ⟨fun D => (E, I, D), fun _ _ h => by simpa using h⟩).card := by
      gcongr with E _
      exact Finset.card_biUnion_le
    _ = ∑ E ∈ (Finset.univ : Finset (Fin L)).powersetCard e,
          ∑ _I ∈ E.powersetCard r, 2 ^ (e - r) := by
      refine Finset.sum_congr rfl fun E hE => Finset.sum_congr rfl fun I hI => ?_
      have hEcard : E.card = e := (Finset.mem_powersetCard.mp hE).2
      have hIsub : I ⊆ E := (Finset.mem_powersetCard.mp hI).1
      have hIcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
      rw [Finset.card_map, Finset.card_powerset, Finset.card_sdiff_of_subset hIsub, hEcard, hIcard]
    _ = L.choose e * e.choose r * 2 ^ (e - r) := by
      have hinner : ∀ E ∈ (Finset.univ : Finset (Fin L)).powersetCard e,
          ∑ _I ∈ E.powersetCard r, 2 ^ (e - r) = e.choose r * 2 ^ (e - r) := by
        intro E hE
        have hEcard : E.card = e := (Finset.mem_powersetCard.mp hE).2
        rw [Finset.sum_const, Finset.card_powersetCard, hEcard, smul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

private theorem decodeAlignPattern_spec {L e r : ℕ}
    {pat : Finset (Fin L) × Finset (Fin L) × Finset (Fin L)}
    (hpat : pat ∈ alignPatternSet L e r) :
    (decodeAlignPattern pat).length = L ∧
      alignEditCount (decodeAlignPattern pat) = e ∧
      alignInsCount (decodeAlignPattern pat) = r := by
  rcases pat with ⟨E, I, D⟩
  simp only [alignPatternSet, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_map,
    Finset.mem_powerset] at hpat
  obtain ⟨E', ⟨_, hE'⟩, I', ⟨hI'E, hI'⟩, D', _, hEq⟩ := hpat
  injection hEq with h1 h2; injection h2 with h2 h3; subst h1; subst h2; subst h3
  refine ⟨List.length_ofFn, ?_, ?_⟩
  · rw [alignEditCount_eq_countP, decodeAlignPattern, countP_ofFn_eq_card]
    have hfilt : (Finset.univ.filter fun q : Fin L =>
        (if q ∈ E' then if q ∈ I' then AlignTag.insOp
          else if q ∈ D' then AlignTag.delOp else AlignTag.subOp
        else AlignTag.matchOp).isEdit = true) = E' := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hqE : q ∈ E'
      · by_cases hqI : q ∈ I'
        · simp [hqE, hqI, AlignTag.isEdit]
        · by_cases hqD : q ∈ D' <;> simp [hqE, hqI, hqD, AlignTag.isEdit]
      · simp [hqE, AlignTag.isEdit]
    rw [hfilt, hE']
  · rw [alignInsCount_eq_count, decodeAlignPattern, count_ofFn_eq_card]
    have hfilt : (Finset.univ.filter fun q : Fin L =>
        (if q ∈ E' then if q ∈ I' then AlignTag.insOp
          else if q ∈ D' then AlignTag.delOp else AlignTag.subOp
        else AlignTag.matchOp) = AlignTag.insOp) = I' := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hqE : q ∈ E'
      · by_cases hqI : q ∈ I'
        · simp [hqE, hqI]
        · by_cases hqD : q ∈ D' <;> simp [hqE, hqI, hqD]
      · have hqI : q ∉ I' := fun h => hqE (hI'E h)
        simp [hqE, hqI]
    rw [hfilt, hI']

private theorem exists_decodeAlignPattern {L e r : ℕ} (ts : List AlignTag)
    (hlen : ts.length = L) (he : alignEditCount ts = e) (hr : alignInsCount ts = r) :
    ∃ pat ∈ alignPatternSet L e r, decodeAlignPattern pat = ts := by
  let f : Fin L → AlignTag := fun q => ts[q.val]'(hlen ▸ q.isLt)
  have hof : List.ofFn f = ts := List.ext_getElem (by simp [hlen]) fun i hi _ => by simp [f]
  let E : Finset (Fin L) := Finset.univ.filter fun q => (f q).isEdit = true
  let I : Finset (Fin L) := Finset.univ.filter fun q => f q = .insOp
  let D : Finset (Fin L) := Finset.univ.filter fun q => f q = .delOp
  have hEcard : E.card = e := by
    rw [← he, ← hof, alignEditCount_eq_countP, countP_ofFn_eq_card]
  have hIcard : I.card = r := by
    rw [← hr, ← hof, alignInsCount_eq_count, count_ofFn_eq_card]
  have hIE : I ⊆ E := fun q hq => by
    simp only [I, E, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    simp [hq, AlignTag.isEdit]
  have hDEI : D ⊆ E \ I := fun q hq => by
    simp only [D, E, I, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    simp [hq, AlignTag.isEdit]
  refine ⟨(E, I, D), ?_, ?_⟩
  · simp only [alignPatternSet, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_map,
      Finset.mem_powerset]
    exact ⟨E, ⟨Finset.subset_univ _, hEcard⟩, I, ⟨hIE, hIcard⟩, D, hDEI, rfl⟩
  · rw [← hof, decodeAlignPattern]; congr 1; funext q
    have hqE : q ∈ E ↔ (f q).isEdit = true := by simp [E]
    have hqI : q ∈ I ↔ f q = .insOp := by simp [I]
    have hqD : q ∈ D ↔ f q = .delOp := by simp [D]
    cases hfq : f q <;>
      simp [hqE, hqI, hqD, hfq, AlignTag.isEdit]

/-- Absorption identity `(n + 1 - k) * C(n + 1, k) = (n + 1) * C(n, k)` for `k ≤ n`. -/
private theorem sub_mul_choose_succ (n k : ℕ) (hk : k ≤ n) :
    (n + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial hk
  have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have hfac2 : (n + 1 - k).factorial = (n + 1 - k) * (n - k).factorial := by
    rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
  have hpos : 0 < k.factorial * (n - k).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
  have hmul : ((n + 1 - k) * (n + 1).choose k) * (k.factorial * (n - k).factorial) =
      ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) := by
    calc
      ((n + 1 - k) * (n + 1).choose k) * (k.factorial * (n - k).factorial)
          = (n + 1).choose k * k.factorial * ((n + 1 - k) * (n - k).factorial) := by ring
      _ = (n + 1).choose k * k.factorial * (n + 1 - k).factorial := by rw [← hfac2]
      _ = (n + 1).factorial := h1
      _ = (n + 1) * n.factorial := hfac1
      _ = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by rw [← h2]
      _ = ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Iterated binomial ratio bound: for `k ≤ m` and `r : ℕ`,
`C(m + r, k) ≤ C(m, k) * ((m + 1) / (m + 1 - k)) ^ r`. -/
private theorem choose_add_le_choose_mul_pow {m k : ℕ} (hkm : k ≤ m) (r : ℕ) :
    ((m + r).choose k : ℝ) ≤
      (m.choose k : ℝ) * (((m + 1 : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep_nat : (m + r + 1 - k) * (m + r + 1).choose k =
        (m + r + 1) * (m + r).choose k := sub_mul_choose_succ (m + r) k (by omega)
    have hstep : ((m + r + 1 - k : ℕ) : ℝ) * ((m + r + 1).choose k : ℝ) =
        ((m + r + 1 : ℕ) : ℝ) * ((m + r).choose k : ℝ) := by exact_mod_cast hstep_nat
    have hd1 : (0 : ℝ) < ((m + r + 1 - k : ℕ) : ℝ) := by
      have : 0 < m + r + 1 - k := by omega
      exact_mod_cast this
    have hd0 : (0 : ℝ) < ((m + 1 - k : ℕ) : ℝ) := by
      have : 0 < m + 1 - k := by omega
      exact_mod_cast this
    have hrat : ((m + r + 1 : ℕ) : ℝ) / ((m + r + 1 - k : ℕ) : ℝ) ≤
        (m + 1 : ℝ) / ((m + 1 - k : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hd1 hd0]
      have hcast1 : ((m + r + 1 - k : ℕ) : ℝ) = (m : ℝ) + (r : ℝ) + 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hcast0 : ((m + 1 - k : ℕ) : ℝ) = (m : ℝ) + 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast1, hcast0]
      push_cast
      nlinarith
    have hval : ((m + (r + 1)).choose k : ℝ) =
        (((m + r + 1 : ℕ) : ℝ) / ((m + r + 1 - k : ℕ) : ℝ)) * ((m + r).choose k : ℝ) := by
      rw [show m + (r + 1) = m + r + 1 by omega, div_mul_eq_mul_div, ← hstep,
        mul_div_cancel_left₀ _ hd1.ne']
    rw [hval, pow_succ]
    have hnonneg : 0 ≤ ((m + r).choose k : ℝ) := by positivity
    calc
      (((m + r + 1 : ℕ) : ℝ) / ((m + r + 1 - k : ℕ) : ℝ)) * ((m + r).choose k : ℝ)
          ≤ ((m + 1 : ℝ) / ((m + 1 - k : ℕ) : ℝ)) * ((m + r).choose k : ℝ) :=
        mul_le_mul_of_nonneg_right hrat hnonneg
      _ ≤ ((m + 1 : ℝ) / ((m + 1 - k : ℕ) : ℝ)) *
            ((m.choose k : ℝ) * (((m + 1 : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ r)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (m.choose k : ℝ) * (((m + 1 : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ r *
            ((m + 1 : ℝ) / ((m + 1 - k : ℕ) : ℝ))) := by ring

/-- Elementary binomial bound: `(1 + 1 / t)^t < 3` for all `t ≥ 1`. -/
private theorem one_add_inv_pow_lt_three {t : ℕ} (ht : 0 < t) :
    (1 + 1 / (t : ℝ)) ^ t < 3 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hfac_ge : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => simp
      | succ j' =>
        rw [Nat.factorial_succ]
        have hprev := ih (by omega)
        have hpow : 2 ^ (j' + 1) = 2 * 2 ^ j' := by ring
        have h2 : 2 ≤ j' + 2 := by omega
        calc
          2 ^ (j' + 1 + 1 - 1) = 2 * 2 ^ j' := by simpa using hpow
          _ ≤ (j' + 2) * (j' + 1).factorial := Nat.mul_le_mul h2 hprev
  have hchoose_le : ∀ j : ℕ, (t.choose j : ℝ) / ((t : ℝ) ^ j) ≤ 1 / (j.factorial : ℝ) := by
    intro j
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hnat : t.choose j * j.factorial ≤ t ^ j := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose t j
      have hle := Nat.descFactorial_le_pow t j
      linarith
    exact_mod_cast hnat
  have hbinom : (1 + 1 / (t : ℝ)) ^ t =
      ∑ j ∈ Finset.range (t + 1), (t.choose j : ℝ) / ((t : ℝ) ^ j) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, one_div, inv_pow, mul_comm, div_eq_mul_inv]
  rw [hbinom]
  have hterm : ∀ j ∈ Finset.range (t + 1),
      (t.choose j : ℝ) / ((t : ℝ) ^ j) ≤
        if j = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (j - 1) := by
    intro j _
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp only [hj0, ↓reduceIte]
      have h1 := hchoose_le j
      have h2 : (1 : ℝ) / (j.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (j - 1) := by
        rw [one_div, one_div, inv_pow]
        have hpow : ((2 : ℝ) ^ (j - 1)) ≤ (j.factorial : ℝ) := by
          exact_mod_cast hfac_ge j (by omega)
        exact inv_anti₀ (by positivity) hpow
      exact h1.trans h2
  calc
    ∑ j ∈ Finset.range (t + 1), (t.choose j : ℝ) / ((t : ℝ) ^ j)
        ≤ ∑ j ∈ Finset.range (t + 1), (if j = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (j - 1)) :=
      Finset.sum_le_sum hterm
    _ = 1 + ∑ j ∈ Finset.range t, (1 / 2 : ℝ) ^ j := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      ring
    _ < 3 := by
      have hgeom : (1 - (1 / 2 : ℝ)) * ∑ j ∈ Finset.range t, (1 / 2 : ℝ) ^ j =
          1 - (1 / 2 : ℝ) ^ t := by
        have := geom_sum_mul_neg (1 / 2 : ℝ) t
        linarith
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
      linarith

/-- Claim 1 under Levenshtein edit distance (`main.tex:409`): for alphabet size `σ > 1`,
non-window suffix positions `i, j < n` (`j ∉ S_{i,k}`), and `m ≥ k`,
`Pr(lcp_k^{edit}(x_i, x_j) ≥ m) ≤ C(m, k) * 3^k / σ^(m - k)`. -/
theorem prob_lcpEdit_ge_le {σ n k m i j : ℕ} [NeZero σ] (hσ : 1 < σ)
    (hin : i < n) (hjn : j < n) (hwin : ¬ exclWindow i k j) (hkm : k ≤ m) :
    stringProb σ n (fun x => m ≤ lcpEdit k ((toWord x).drop i) ((toWord x).drop j)) ≤
      (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by positivity
  -- Case 1: `m = k` (RHS = 3^k ≥ 1).
  rcases hkm.eq_or_lt with rfl | hkm_lt
  · have h1 : (1 : ℝ) ≤ (k.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (k - k)) := by
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, div_one]
      exact one_le_pow₀ (by norm_num)
    exact (stringProb_le_one σ n _).trans h1
  -- Case 2: `(σ : ℝ) < (m + 1) / (m + 1 - k)` implies `σ^(m - k) < 3^k`, so `1 ≤ RHS`.
  by_cases hσ_small : (σ : ℝ) < (m + 1 : ℝ) / ((m + 1 - k : ℕ) : ℝ)
  · set t := m - k
    have ht_pos : 0 < t := by omega
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one] at hσ_small
      rw [div_self (by positivity)] at hσ_small
      have : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
      linarith
    have hσ_lt_bern : (σ : ℝ) < (1 + 1 / (t : ℝ)) ^ k := by
      have hcast : ((m + 1 - k : ℕ) : ℝ) = (t : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast [t]; rw [Nat.cast_sub (by omega)]; ring
      have hfrac : (m + 1 : ℝ) / ((m + 1 - k : ℕ) : ℝ) ≤ 1 + (k : ℝ) * (1 / (t : ℝ)) := by
        rw [hcast]
        have hm_eq : (m + 1 : ℝ) = (t : ℝ) + 1 + (k : ℝ) := by
          exact_mod_cast (show m + 1 = t + 1 + k by omega)
        rw [hm_eq, add_div, div_self (by positivity), mul_one_div]
        gcongr
        linarith
      have hinv_nn : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
      have hbern : 1 + (k : ℝ) * (1 / (t : ℝ)) ≤ (1 + 1 / (t : ℝ)) ^ k :=
        one_add_mul_le_pow (by linarith) k
      exact hσ_small.trans_le (hfrac.trans hbern)
    have hpow_lt : (σ : ℝ) ^ t < (3 : ℝ) ^ k := by
      have h1 : (σ : ℝ) ^ t < ((1 + 1 / (t : ℝ)) ^ k) ^ t :=
        pow_lt_pow_left₀ hσ_lt_bern hσ_pos.le (by omega)
      have h2 : ((1 + 1 / (t : ℝ)) ^ k) ^ t = ((1 + 1 / (t : ℝ)) ^ t) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]
      have h3 : ((1 + 1 / (t : ℝ)) ^ t) ^ k < (3 : ℝ) ^ k :=
        pow_lt_pow_left₀ (one_add_inv_pow_lt_three ht_pos) (by positivity) (by omega)
      linarith
    have hchoose1 : (1 : ℝ) ≤ (m.choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ m)
    have h1 : (1 : ℝ) ≤ (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ t) := by
      rw [one_le_div (by positivity)]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
    exact (stringProb_le_one σ n _).trans h1
  -- Case 3: `(m + 1) / (m + 1 - k) ≤ σ`; apply padded alignment union bound.
  push Not at hσ_small
  -- Check that if `i + m > n`, the event is empty.
  by_cases him : i + m ≤ n
  · -- Event predicate for a fixed `(r, pat)` with `r ≤ k` and `pat ∈ alignPatternSet (m + r) k r`.
    let matchEvent (r : ℕ)
        (pat : Finset (Fin (m + r)) × Finset (Fin (m + r)) × Finset (Fin (m + r)))
        (x : Fin n → Fin σ) : Prop :=
      ∀ p ∈ alignMatchPairs (decodeAlignPattern pat) i j,
        ∃ (h1 : p.1 < n) (h2 : p.2 < n), x ⟨p.1, h1⟩ = x ⟨p.2, h2⟩
    have hbound_pat : ∀ r ∈ Finset.range (k + 1),
        ∀ pat ∈ alignPatternSet (m + r) k r,
        stringProb σ n (matchEvent r pat) ≤ 1 / ((σ : ℝ) ^ (m + r - k)) := by
      intro r hr pat hpat
      have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hspec := decodeAlignPattern_spec hpat
      set ts := decodeAlignPattern pat
      set pairs := alignMatchPairs ts i j
      have hpairs_len : pairs.length = m + r - k := by
        have hlen := length_alignMatchPairs ts i j
        have h1 : ts.length = m + r := hspec.1
        have h2 : alignEditCount ts = k := hspec.2.1
        dsimp only [pairs]
        omega
      by_cases hall : ∀ p ∈ pairs, p.1 < n ∧ p.2 < n
      · -- Orient each pair so `a.val < b.val` using `¬ exclWindow i k j` (`|j - i| > k`).
        have hbounds := alignMatchPairs_bounds ts i j
        have hnd := alignMatchPairs_nodup ts i j
        have hts_edit_eq : alignEditCount ts = k := hspec.2.1
        rcases (not_exclWindow_iff i k j).mp hwin with hij_big | hji_big
        · -- `i + k < j`: every match pair has `p.1 < p.2` and distinct `p.2`.
          let E : List (Fin n × Fin n) :=
            pairs.pmap (fun p hp => (⟨p.1, (hall p hp).1⟩, ⟨p.2, (hall p hp).2⟩)) (fun _ h => h)
          have hElen : E.length = m + r - k := by simp [E, hpairs_len]
          have hElt : ∀ q ∈ E, q.1.val < q.2.val := by
            intro q hq
            obtain ⟨p, hp, rfl⟩ := List.mem_pmap.mp hq
            have hb := hbounds p hp
            dsimp; omega
          have hEnd : (E.map Prod.snd).Nodup := by
            have hmap : (E.map Prod.snd).map Fin.val = pairs.map Prod.snd := by
              rw [List.map_map, List.map_pmap]
              simp
            exact List.Nodup.of_map Fin.val (hmap ▸ hnd.2)
          have hequiv : ∀ x : Fin n → Fin σ, matchEvent r pat x ↔ ∀ q ∈ E, x q.1 = x q.2 := by
            intro x
            constructor
            · intro hM q hq
              obtain ⟨p, hp, rfl⟩ := List.mem_pmap.mp hq
              obtain ⟨_, _, heq⟩ := hM p hp
              exact heq
            · intro hE p hp
              exact ⟨(hall p hp).1, (hall p hp).2, hE _ (List.mem_pmap.mpr ⟨p, hp, rfl⟩)⟩
          have hpeq : stringProb σ n (matchEvent r pat) =
              stringProb σ n (fun x => ∀ q ∈ E, x q.1 = x q.2) := by
            simp only [stringProb_eq_card_div]
            congr 3; ext x; simp [hequiv x]
          rw [hpeq, stringProb_acyclic_eq_constraints E hElt hEnd, hElen]
        · -- `j + k < i`: swap coordinates so every pair has `p.2 < p.1` and distinct `p.1`.
          let E : List (Fin n × Fin n) :=
            pairs.pmap (fun p hp => (⟨p.2, (hall p hp).2⟩, ⟨p.1, (hall p hp).1⟩)) (fun _ h => h)
          have hElen : E.length = m + r - k := by simp [E, hpairs_len]
          have hElt : ∀ q ∈ E, q.1.val < q.2.val := by
            intro q hq
            obtain ⟨p, hp, rfl⟩ := List.mem_pmap.mp hq
            have hb := hbounds p hp
            dsimp; omega
          have hEnd : (E.map Prod.snd).Nodup := by
            have hmap : (E.map Prod.snd).map Fin.val = pairs.map Prod.fst := by
              rw [List.map_map, List.map_pmap]
              simp
            exact List.Nodup.of_map Fin.val (hmap ▸ hnd.1)
          have hequiv : ∀ x : Fin n → Fin σ, matchEvent r pat x ↔ ∀ q ∈ E, x q.1 = x q.2 := by
            intro x
            constructor
            · intro hM q hq
              obtain ⟨p, hp, rfl⟩ := List.mem_pmap.mp hq
              obtain ⟨_, _, heq⟩ := hM p hp
              exact heq.symm
            · intro hE p hp
              exact ⟨(hall p hp).1, (hall p hp).2, (hE _ (List.mem_pmap.mpr ⟨p, hp, rfl⟩)).symm⟩
          have hpeq : stringProb σ n (matchEvent r pat) =
              stringProb σ n (fun x => ∀ q ∈ E, x q.1 = x q.2) := by
            simp only [stringProb_eq_card_div]
            congr 3; ext x; simp [hequiv x]
          rw [hpeq, stringProb_acyclic_eq_constraints E hElt hEnd, hElen]
      · -- Some match pair falls out of bounds, so `matchEvent r pat` is empty.
        have hzero : stringProb σ n (matchEvent r pat) = 0 := by
          rw [stringProb_eq_card_div]
          have hfilt : (Finset.univ.filter (matchEvent r pat)) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hM
            apply hall
            intro p hp
            obtain ⟨h1, h2, _⟩ := hM p hp
            exact ⟨h1, h2⟩
          rw [hfilt]; simp
        rw [hzero]; positivity
    -- Every `x` with `m ≤ lcpEdit k x_i x_j` satisfies `matchEvent r pat x` for some `r, pat`.
    have himp : ∀ x : Fin n → Fin σ,
        m ≤ lcpEdit k ((toWord x).drop i) ((toWord x).drop j) →
        ∃ r ∈ Finset.range (k + 1), ∃ pat ∈ alignPatternSet (m + r) k r, matchEvent r pat x := by
      intro x hx
      obtain ⟨_, m', hm'_le, hdist⟩ := le_lcpEdit_iff.mp hx
      have hm'_le' : j + m' ≤ n := by
        simp only [List.length_drop, length_toWord] at hm'_le; omega
      set u := ((toWord x).drop i).take m
      set v := ((toWord x).drop j).take m'
      have ⟨hsrc, htgt, hcost⟩ := optScript_spec Costs.unit u v
      set s := optScript Costs.unit u v
      have hcost_le : EditScript.cost Costs.unit s ≤ k := by
        rwa [← levenshteinDist_eq_optScript_cost]
      set ts0 := editScriptToTags s
      have hspec0 := editScriptToTags_spec s
      have hulen : u.length = m := by
        simp only [u, List.length_take, List.length_drop, length_toWord]; omega
      have hvlen : v.length = m' := by
        simp only [v, List.length_take, List.length_drop, length_toWord]; omega
      have hsrc0 : alignSrcLen ts0 = m := by rw [hspec0.1, hsrc, hulen]
      have htgt0 : alignTgtLen ts0 = m' := by rw [hspec0.2.1, htgt, hvlen]
      have hedit0 : alignEditCount ts0 ≤ k := by rw [hspec0.2.2]; exact hcost_le
      set d := k - alignEditCount ts0
      have hd_le : d + alignEditCount ts0 ≤ ts0.length := by
        have := alignSrcLen_add_ins ts0
        omega
      set ts := padAlignTags d ts0
      have hpad := padAlignTags_spec d ts0 hd_le
      set r := alignInsCount ts
      have hts_edit : alignEditCount ts = k := by
        have h1 : alignEditCount ts = alignEditCount ts0 + d := hpad.2.2.2.2.1
        omega
      have hr_le : r ≤ k := (alignInsCount_le_alignEditCount ts).trans_eq hts_edit
      have hts_len : ts.length = m + r := by
        have h1 := alignSrcLen_add_ins ts
        have h2 : alignSrcLen ts = alignSrcLen ts0 := hpad.2.1
        omega
      obtain ⟨pat, hpat_mem, hpat_eq⟩ := exists_decodeAlignPattern ts hts_len hts_edit rfl
      refine ⟨r, Finset.mem_range.mpr (by omega), pat, hpat_mem, ?_⟩
      intro p hp
      rw [hpat_eq] at hp
      have hp0 : p ∈ alignMatchPairs ts0 i j := hpad.2.2.2.2.2 i j p hp
      have hb0 := alignMatchPairs_bounds ts0 i j p hp0
      have hp1 : p.1 < n := by omega
      have hp2 : p.2 < n := by omega
      refine ⟨hp1, hp2, ?_⟩
      -- Apply `editScriptToTags_match_eq` to the prefixes of `toWord x`.
      have hu_drop : ((toWord x).take (i + m)).drop i = EditScript.src s := by
        rw [hsrc]
        dsimp only [u]
        rw [List.drop_take, show i + m - i = m by omega]
      have hv_drop : ((toWord x).take (j + m')).drop j = EditScript.tgt s := by
        rw [htgt]
        dsimp only [v]
        rw [List.drop_take, show j + m' - j = m' by omega]
      have hmeq := editScriptToTags_match_eq s i j ((toWord x).take (i + m))
        ((toWord x).take (j + m')) hu_drop hv_drop p hp0
      have hleft : ((toWord x).take (i + m))[p.1]? = some (x ⟨p.1, hp1⟩) := by
        rw [List.getElem?_eq_getElem (by rw [List.length_take, length_toWord]; omega)]
        simp [toWord]
      have hright : ((toWord x).take (j + m'))[p.2]? = some (x ⟨p.2, hp2⟩) := by
        rw [List.getElem?_eq_getElem (by rw [List.length_take, length_toWord]; omega)]
        simp [toWord]
      rw [hleft, hright] at hmeq
      exact Option.some.inj hmeq
    -- Apply union bound over `r` and `pat`.
    have hsum_r : ∀ r ∈ Finset.range (k + 1),
        stringProb σ n (fun x => ∃ pat ∈ alignPatternSet (m + r) k r, matchEvent r pat x) ≤
          (m.choose k : ℝ) * (k.choose r : ℝ) * (2 : ℝ) ^ (k - r) / ((σ : ℝ) ^ (m - k)) := by
      intro r hr
      have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1 : stringProb σ n (fun x => ∃ pat ∈ alignPatternSet (m + r) k r, matchEvent r pat x)
          ≤ ∑ pat ∈ alignPatternSet (m + r) k r, stringProb σ n (matchEvent r pat) :=
        stringProb_exists_le_sum _ (matchEvent r)
      have h2 : ∑ pat ∈ alignPatternSet (m + r) k r, stringProb σ n (matchEvent r pat)
          ≤ ((alignPatternSet (m + r) k r).card : ℝ) / ((σ : ℝ) ^ (m + r - k)) := by
        calc
          ∑ pat ∈ alignPatternSet (m + r) k r, stringProb σ n (matchEvent r pat)
              ≤ ∑ _pat ∈ alignPatternSet (m + r) k r, (1 / ((σ : ℝ) ^ (m + r - k))) :=
            Finset.sum_le_sum fun pat hpat => hbound_pat r hr pat hpat
          _ = ((alignPatternSet (m + r) k r).card : ℝ) / ((σ : ℝ) ^ (m + r - k)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hcard : ((alignPatternSet (m + r) k r).card : ℝ) ≤
          ((m + r).choose k : ℝ) * (k.choose r : ℝ) * (2 : ℝ) ^ (k - r) := by
        exact_mod_cast card_alignPatternSet_le (m + r) k r
      have hchoose_r : ((m + r).choose k : ℝ) ≤ (m.choose k : ℝ) * (σ : ℝ) ^ r := by
        have hA := choose_add_le_choose_mul_pow (by omega : k ≤ m) r
        have hB : (((m + 1 : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ r) ≤ (σ : ℝ) ^ r :=
          pow_le_pow_left₀ (by positivity) hσ_small r
        exact hA.trans (mul_le_mul_of_nonneg_left hB (by positivity))
      have hpow_split : (σ : ℝ) ^ (m + r - k) = (σ : ℝ) ^ (m - k) * (σ : ℝ) ^ r := by
        rw [← pow_add]; congr 1; omega
      calc
        stringProb σ n (fun x => ∃ pat ∈ alignPatternSet (m + r) k r, matchEvent r pat x)
            ≤ ((alignPatternSet (m + r) k r).card : ℝ) / ((σ : ℝ) ^ (m + r - k)) := h1.trans h2
        _ ≤ (((m + r).choose k : ℝ) * (k.choose r : ℝ) * (2 : ℝ) ^ (k - r)) /
              ((σ : ℝ) ^ (m + r - k)) := by gcongr
        _ ≤ (((m.choose k : ℝ) * (σ : ℝ) ^ r) * (k.choose r : ℝ) * (2 : ℝ) ^ (k - r)) /
              ((σ : ℝ) ^ (m - k) * (σ : ℝ) ^ r) := by rw [hpow_split]; gcongr
        _ = (m.choose k : ℝ) * (k.choose r : ℝ) * (2 : ℝ) ^ (k - r) / ((σ : ℝ) ^ (m - k)) := by
            have hne : (σ : ℝ) ^ r ≠ 0 := by positivity
            field_simp
    -- Sum over `r = 0..k` using the binomial theorem `∑ C(k, r) 2^(k - r) = (1 + 2)^k = 3^k`.
    have hbinom :
        ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (2 : ℝ) ^ (k - r) = (3 : ℝ) ^ k := by
      have h := add_pow (1 : ℝ) (2 : ℝ) k
      norm_num at h
      rw [h]
      refine Finset.sum_congr rfl fun r _ => by ring
    calc
      stringProb σ n (fun x => m ≤ lcpEdit k ((toWord x).drop i) ((toWord x).drop j))
          ≤ stringProb σ n (fun x => ∃ r ∈ Finset.range (k + 1),
              ∃ pat ∈ alignPatternSet (m + r) k r, matchEvent r pat x) :=
        stringProb_mono himp
      _ ≤ ∑ r ∈ Finset.range (k + 1),
            stringProb σ n (fun x => ∃ pat ∈ alignPatternSet (m + r) k r, matchEvent r pat x) :=
        stringProb_exists_le_sum _ _
      _ ≤ ∑ r ∈ Finset.range (k + 1),
            (m.choose k : ℝ) * (k.choose r : ℝ) * (2 : ℝ) ^ (k - r) / ((σ : ℝ) ^ (m - k)) :=
        Finset.sum_le_sum hsum_r
      _ = ((m.choose k : ℝ) / ((σ : ℝ) ^ (m - k))) *
            ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (2 : ℝ) ^ (k - r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      _ = (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) := by
        rw [hbinom]; ring
  · have hempty : ∀ x : Fin n → Fin σ,
        ¬ (m ≤ lcpEdit k ((toWord x).drop i) ((toWord x).drop j)) := by
      intro x hx
      have hle := lcpEdit_le_length_left k ((toWord x).drop i) ((toWord x).drop j)
      simp only [List.length_drop, length_toWord] at hle
      omega
    have hzero : stringProb σ n
        (fun x => m ≤ lcpEdit k ((toWord x).drop i) ((toWord x).drop j)) = 0 := by
      rw [stringProb_eq_card_div]
      have hfilt : (Finset.univ.filter fun x : Fin n → Fin σ =>
          m ≤ lcpEdit k ((toWord x).drop i) ((toWord x).drop j)) = ∅ := by
        ext x; simp [hempty x]
      rw [hfilt]; simp
    rw [hzero]; positivity

end ClaimOneEdit

section IndependentStrings

/-- Split a concatenated uniform random string of length `n₁ + n₂` into two independent strings:
Hamming `k`-error LCP tail bound for Sections 5 and 6. -/
theorem prob_lcpHamming_indep_ge_le {σ n₁ n₂ k m i j : ℕ} [NeZero σ]
    (hi : i < n₁) (hj : j < n₂) (hkm : k ≤ m) :
    stringProb σ (n₁ + n₂) (fun xy =>
        let x := (toWord xy).take n₁
        let y := (toWord xy).drop n₁
        m ≤ lcpHamming k (x.drop i) (y.drop j)) ≤
      (m.choose k : ℝ) / ((σ : ℝ) ^ (m - k)) := by
  have himp : ∀ xy : Fin (n₁ + n₂) → Fin σ,
      m ≤ lcpHamming k (((toWord xy).take n₁).drop i) (((toWord xy).drop n₁).drop j) →
      m ≤ lcpHamming k ((toWord xy).drop i) ((toWord xy).drop (n₁ + j)) := by
    intro xy hx
    rw [le_lcpHamming_iff] at hx ⊢
    have hlen1 : (((toWord xy).take n₁).drop i).length = n₁ - i := by
      rw [List.length_drop, List.length_take, length_toWord]; omega
    have htake1 : (((toWord xy).take n₁).drop i).take m = ((toWord xy).drop i).take m := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have hdrop2 : ((toWord xy).drop n₁).drop j = (toWord xy).drop (n₁ + j) := by
      rw [List.drop_drop, Nat.add_comm]
    rw [htake1, hdrop2] at hx
    refine ⟨by rw [List.length_drop, length_toWord]; omega,
      by simpa [hdrop2] using hx.2.1, hx.2.2⟩
  exact (stringProb_mono himp).trans
    (prob_lcpHamming_ge_le (σ := σ) (n := n₁ + n₂) (i := i) (j := n₁ + j)
      (by omega) (by omega) hkm)

/-- Edit-distance `k`-error LCP tail bound for two independent random strings of lengths `n₁, n₂`
(embedded in a single uniform string of length `n₁ + n₂` with `k`-separator shift `n₁ + k` so
the two substrings are disjoint and separated by more than `k`). -/
theorem prob_lcpEdit_indep_ge_le {σ n₁ n₂ k m i j : ℕ} [NeZero σ] (hσ : 1 < σ)
    (hi : i < n₁) (hj : j < n₂) (hkm : k ≤ m) :
    stringProb σ (n₁ + n₂) (fun xy =>
        let x := (toWord xy).take n₁
        let y := (toWord xy).drop n₁
        m ≤ lcpEdit k (x.drop i) (y.drop j)) ≤
      (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) := by
  -- Embed `Fin (n₁ + n₂) → Fin σ` into `Fin (n₁ + k + n₂) → Fin σ` by inserting `k` dummy
  -- positions between the two strings so that `i + k < (n₁ + k) + j`.
  let E_indep (xy : Fin (n₁ + n₂) → Fin σ) : Prop :=
    m ≤ lcpEdit k (((toWord xy).take n₁).drop i) (((toWord xy).drop n₁).drop j)
  let E_pad (z : Fin (n₁ + k + n₂) → Fin σ) : Prop :=
    m ≤ lcpEdit k ((toWord z).drop i) ((toWord z).drop (n₁ + k + j))
  -- Cardinality bridge: each `xy` in `E_indep` has `σ^k` padded extensions in `E_pad`.
  have hprob_le : stringProb σ (n₁ + n₂) E_indep ≤ stringProb σ (n₁ + k + n₂) E_pad := by
    rw [stringProb_eq_card_div, stringProb_eq_card_div]
    have hσ_pos : (0 : ℝ) < (σ : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (σ : ℝ) ^ (n₁ + k + n₂) = (σ : ℝ) ^ (n₁ + n₂) * (σ : ℝ) ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← mul_assoc]
    have hcard_le : (Finset.univ.filter E_indep).card * σ ^ k ≤
        (Finset.univ.filter E_pad).card := by
      have hprod : ((Finset.univ.filter E_indep) ×ˢ (Finset.univ : Finset (Fin k → Fin σ))).card =
          (Finset.univ.filter E_indep).card * σ ^ k := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
      rw [← hprod]
      let stitch (p : (Fin (n₁ + n₂) → Fin σ) × (Fin k → Fin σ)) : Fin (n₁ + k + n₂) → Fin σ :=
        fun idx =>
          if h1 : idx.val < n₁ then p.1 ⟨idx.val, by omega⟩
          else if h2 : idx.val < n₁ + k then p.2 ⟨idx.val - n₁, by omega⟩
          else p.1 ⟨idx.val - k, by omega⟩
      refine Finset.card_le_card_of_injOn stitch ?_ ?_
      · rintro ⟨xy, pad⟩ hp
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, E_indep] at hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, E_pad]
        obtain ⟨hm_le, m', hm'_le, hdist⟩ := le_lcpEdit_iff.mp hp.1
        have hlen_x : (((toWord xy).take n₁).drop i).length = n₁ - i := by
          rw [List.length_drop, List.length_take, length_toWord]; omega
        have hlen_y : (((toWord xy).drop n₁).drop j).length = n₂ - j := by
          rw [List.length_drop, List.length_drop, length_toWord]; omega
        have hm_n1 : i + m ≤ n₁ := by omega
        have hm'_n2 : j + m' ≤ n₂ := by omega
        have htake1 : ((toWord (stitch (xy, pad))).drop i).take m =
            (((toWord xy).take n₁).drop i).take m := by
          refine List.ext_getElem (by simp [toWord]; omega) fun t ht1 ht2 => ?_
          have ht : t < m := by
            simp only [List.length_take, List.length_drop, length_toWord] at ht1; omega
          simp only [List.getElem_take, List.getElem_drop, toWord, List.getElem_ofFn, stitch]
          have hlt1 : i + t < n₁ := by omega
          simp [hlt1]
        have htake2 : ((toWord (stitch (xy, pad))).drop (n₁ + k + j)).take m' =
            (((toWord xy).drop n₁).drop j).take m' := by
          refine List.ext_getElem (by simp [toWord]; omega) fun t ht1 ht2 => ?_
          have ht : t < m' := by
            simp only [List.length_take, List.length_drop, length_toWord] at ht1; omega
          simp only [List.getElem_take, List.getElem_drop, toWord, List.getElem_ofFn, stitch]
          have h1 : ¬ (n₁ + k + j + t < n₁) := by omega
          have h2 : ¬ (n₁ + k + j + t < n₁ + k) := by omega
          simp only [h1, ↓reduceDIte, h2]
          congr 1
          refine Fin.ext ?_
          dsimp
          omega
        rw [le_lcpEdit_iff]
        refine ⟨by rw [List.length_drop, length_toWord]; omega, m',
          by rw [List.length_drop, length_toWord]; omega, ?_⟩
        rw [htake1, htake2]
        exact hdist
      · rintro ⟨xy₁, pad₁⟩ _ ⟨xy₂, pad₂⟩ _ hEq
        have hxy : xy₁ = xy₂ := by
          funext idx
          by_cases h1 : idx.val < n₁
          · have := congrFun hEq ⟨idx.val, by omega⟩
            simpa [stitch, h1] using this
          · have := congrFun hEq ⟨idx.val + k, by omega⟩
            have ha : ¬ (idx.val + k < n₁) := by omega
            have hb : ¬ (idx.val + k < n₁ + k) := by omega
            simp only [stitch, ha, ↓reduceDIte, hb] at this
            simpa [show idx.val + k - k = idx.val by omega] using this
        have hpad : pad₁ = pad₂ := by
          funext idx
          have := congrFun hEq ⟨n₁ + idx.val, by omega⟩
          have ha : ¬ (n₁ + idx.val < n₁) := by omega
          have hb : n₁ + idx.val < n₁ + k := by omega
          simp only [stitch, ha, ↓reduceDIte, hb] at this
          simpa [show n₁ + idx.val - n₁ = idx.val by omega] using this
        exact Prod.ext hxy hpad
    have hcard_leR : ((Finset.univ.filter E_indep).card : ℝ) * (σ : ℝ) ^ k ≤
        ((Finset.univ.filter E_pad).card : ℝ) := by exact_mod_cast hcard_le
    nlinarith [pow_pos hσ_pos (n₁ + n₂)]
  exact hprob_le.trans
    (prob_lcpEdit_ge_le (σ := σ) (n := n₁ + k + n₂) hσ (i := i) (j := n₁ + k + j)
      (by omega) (by omega) (by rw [not_exclWindow_iff]; omega) hkm)

end IndependentStrings


end Papers.arxiv_1801_04425
