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

public import Papers.arxiv_1806_05936.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.RE

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.KolmogorovComplexity.Kraft
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import PaperLib.Computability.KolmogorovComplexity.Symmetry
import PaperLib.Computability.Primrec.NormalForm

/-!
# Kolmogorov Complexity Preliminaries for Single-Source Extractors

This module formalizes the Kolmogorov complexity toolkit used throughout `arXiv:1806.05936v1`:

- `Papers.arxiv_1806_05936.fact_measureC`: Fact 2.1, bounding the size of sets of strings of
  bounded plain Kolmogorov complexity (`|A| < 2 ^ (r + 1)`), together with real-threshold and
  non-empty high-complexity selection variants.
- `Papers.arxiv_1806_05936.prop_small_ce_sets`: Proposition 2.2, bounding `plainComplexity σ`
  for members of uniformly c.e. finite sets `(U_n)_{n ≥ 1}` with `|U_n| ≤ 2 ^ (k_n)`.
- `Papers.arxiv_1806_05936.exists_padding_const_plainComplexity`: classical Kolmogorov padding
  lemma used in Theorem 4.4.
- `Papers.arxiv_1806_05936.plainComplexity_partrec_family_le`,
  `Papers.arxiv_1806_05936.exists_length_eq_plainComplexity_between`: information conservation
  under finite families of partial computable maps and shift-bit complexity interpolation.
- `Papers.arxiv_1806_05936.rem_lower_bound_for_f`, `Papers.arxiv_1806_05936.rem_lb2`:
  information-conservation lower bounds `f(n) ≥ (β / α) * n - O(1)` for total and partial
  extractor witnesses when `α ∈ (0, 1)`.

## Source correspondence

- `dimension_extractors_6.tex`:
  Remark 1.6 (L152–154),
  Remark 1.9 (L305–307),
  Fact 2.1 (L332–337),
  Proposition 2.2 (L350–358),
  and the padding lemma cited in Theorem 4.4 (L1055).
- Adapted from `arXiv:1806.05936v1`.

## Formalization Notes

- Remarks 1.6 and 1.9 require `α ∈ (0, 1)` (omitted in the printed remarks); see `README.md`
  `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_1806_05936

open Computability Encodable Denumerable
open scoped Finset

section CountingAndFacts

/-- If every string `σ ∈ A` has plain Kolmogorov complexity at most `r`, then
`A.card < 2 ^ (r + 1)`. -/
theorem fact_measureC {A : Finset (List Bool)} {r : ℕ}
    (h : ∀ σ ∈ A, plainComplexity σ ≤ r) : A.card < 2 ^ (r + 1) := by
  have hsub : (A : Set (List Bool)) ⊆ {σ : List Bool | plainComplexity σ < r + 1} := by
    intro σ hσ
    exact Nat.lt_succ_of_le (h σ (Finset.mem_coe.mp hσ))
  have hfin : {σ : List Bool | plainComplexity σ < r + 1}.Finite :=
    finite_plainComplexity_lt (r + 1)
  have : Finite {σ : List Bool | plainComplexity σ < r + 1} := hfin.to_subtype
  have hcard : Nat.card (A : Set (List Bool)) ≤
      Nat.card {σ : List Bool | plainComplexity σ < r + 1} :=
    Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hlt : A.card ≤ 2 ^ (r + 1) - 1 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using
      hcard.trans (card_plainComplexity_lt (r + 1))
  have hpos : 0 < 2 ^ (r + 1) := by positivity
  omega

/-- Every finite set `A` of cardinality at least `2 ^ s` contains a string `σ ∈ A` with
`s ≤ plainComplexity σ`. -/
theorem exists_mem_le_plainComplexity_of_two_pow_le {A : Finset (List Bool)} {s : ℕ}
    (h : 2 ^ s ≤ A.card) : ∃ σ ∈ A, s ≤ plainComplexity σ := by
  by_contra hcon
  push Not at hcon
  cases s with
  | zero =>
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨σ, hσ⟩ := hne
    exact absurd (Nat.zero_le (plainComplexity σ)) (not_le_of_gt (hcon σ hσ))
  | succ s' =>
    have hle : ∀ σ ∈ A, plainComplexity σ ≤ s' := fun σ hσ ↦ Nat.lt_succ_iff.mp (hcon σ hσ)
    have hlt := fact_measureC hle
    omega

/-- Real-threshold counting bound: if every `σ ∈ A` satisfies `C(σ) < r`, then
`A.card < 2 ^ (r + 1)`. -/
theorem fact_measureC_lt_real {A : Finset (List Bool)} {r : ℝ}
    (h : ∀ σ ∈ A, (plainComplexity σ : ℝ) < r) : (A.card : ℝ) < (2 : ℝ) ^ (r + 1) := by
  by_cases hr : r ≤ 0
  · have hA : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      have hlt := h σ hσ
      have hnn : (0 : ℝ) ≤ (plainComplexity σ : ℝ) := Nat.cast_nonneg _
      linarith
    subst hA
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · push Not at hr
    let m : ℕ := Nat.floor r
    have hlt : ∀ σ ∈ A, plainComplexity σ ≤ m := by
      intro σ hσ
      have h1 : (plainComplexity σ : ℝ) < r := h σ hσ
      have hm1 : r < ((m + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one r
      have h2 : plainComplexity σ < m + 1 := by exact_mod_cast h1.trans hm1
      omega
    have hcard : A.card < 2 ^ (m + 1) := fact_measureC hlt
    have hreal : (A.card : ℝ) < (2 : ℝ) ^ (m + 1) := by exact_mod_cast hcard
    have hpow : (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hm_le : (m : ℝ) ≤ r := Nat.floor_le hr.le
      push_cast
      linarith
    rw [Real.rpow_natCast] at hpow
    exact hreal.trans_le hpow

/-- If every `σ ∈ A` satisfies `C(σ) < r - 1`, then `A.card ≤ 2 ^ r`. -/
theorem card_le_two_pow_of_plainComplexity_lt_sub_one {A : Finset (List Bool)} {r : ℝ}
    (h : ∀ σ ∈ A, (plainComplexity σ : ℝ) < r - 1) : (A.card : ℝ) ≤ (2 : ℝ) ^ r := by
  have hlt := fact_measureC_lt_real h
  simpa [sub_add_cancel] using hlt.le

/-- Real-threshold pigeonhole bound: if `A` is nonempty and `2 ^ r ≤ A.card`, then some `σ ∈ A`
satisfies `r - 1 < C(σ)`. -/
theorem exists_mem_gt_plainComplexity_real {A : Finset (List Bool)} (hA : A.Nonempty) {r : ℝ}
    (h : (2 : ℝ) ^ r ≤ (A.card : ℝ)) : ∃ σ ∈ A, r - 1 < (plainComplexity σ : ℝ) := by
  by_contra hcon
  push Not at hcon
  by_cases hr1 : r - 1 < 0
  · obtain ⟨σ, hσ⟩ := hA
    have hnn : (0 : ℝ) ≤ (plainComplexity σ : ℝ) := Nat.cast_nonneg _
    linarith [hcon σ hσ]
  · push Not at hr1
    let m : ℕ := Nat.floor (r - 1)
    have hle : ∀ σ ∈ A, plainComplexity σ ≤ m := fun σ hσ ↦ Nat.le_floor (hcon σ hσ)
    have hcard : (A.card : ℝ) < (2 : ℝ) ^ (m + 1) := by exact_mod_cast fact_measureC hle
    have hpow : (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hm_le : (m : ℝ) ≤ r - 1 := Nat.floor_le hr1
      push_cast
      linarith
    rw [Real.rpow_natCast] at hpow
    linarith

end CountingAndFacts

section SmallCESets

private def enumDistinctStep (step : (ℕ × List Bool) → ℕ → Bool)
    (n : ℕ) (m : ℕ) (prev : List (List Bool)) : List (List Bool) :=
  let τ : List Bool := binaryWordEquiv m.unpair.1
  if step (n, τ) m.unpair.2 && decide (prev.length ≤ prev.findIdx fun x ↦ decide (x = τ)) then
    prev ++ [τ]
  else prev

private def enumDistinctU (step : (ℕ × List Bool) → ℕ → Bool) (n m : ℕ) : List (List Bool) :=
  Nat.rec [] (enumDistinctStep step n) m

private lemma enumDistinctU_zero (step : (ℕ × List Bool) → ℕ → Bool) (n : ℕ) :
    enumDistinctU step n 0 = [] := rfl

private lemma enumDistinctU_succ (step : (ℕ × List Bool) → ℕ → Bool) (n m : ℕ) :
    enumDistinctU step n (m + 1) = enumDistinctStep step n m (enumDistinctU step n m) := rfl

private lemma primrec₂_enumDistinctU {step : (ℕ × List Bool) → ℕ → Bool}
    (hstep : Primrec₂ step) : Primrec₂ (enumDistinctU step) := by
  have hτ : Primrec (fun a : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      binaryWordEquiv a.2.1.unpair.1) :=
    primrec_binaryWordEquiv.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))
  have ht : Primrec (fun a : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦ a.2.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
  have hp : Primrec₂ (fun (a : (ℕ × ℕ) × (ℕ × List (List Bool))) (x : List Bool) ↦
      decide (x = binaryWordEquiv a.2.1.unpair.1)) :=
    ((Primrec.eq.comp Primrec.snd (hτ.comp Primrec.fst)).decide).to₂
  have hfind : Primrec (fun a : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      a.2.2.findIdx fun x ↦ decide (x = binaryWordEquiv a.2.1.unpair.1)) :=
    Primrec.list_findIdx (Primrec.snd.comp Primrec.snd) hp
  have hlen : Primrec (fun a : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦ a.2.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  have hnotmem : Primrec (fun a : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      decide (a.2.2.length ≤
        a.2.2.findIdx fun x ↦ decide (x = binaryWordEquiv a.2.1.unpair.1))) :=
    PrimrecPred.decide (Primrec.nat_le.comp hlen hfind)
  have hs := hstep.comp ((Primrec.fst.comp Primrec.fst).pair hτ) ht
  have hcond : Primrec (fun a : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      step (a.1.1, binaryWordEquiv a.2.1.unpair.1) a.2.1.unpair.2 &&
        decide (a.2.2.length ≤
          a.2.2.findIdx fun x ↦ decide (x = binaryWordEquiv a.2.1.unpair.1))) :=
    Primrec.and.comp hs hnotmem
  have hstep_prim : Primrec (fun a : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      enumDistinctStep step a.1.1 a.2.1 a.2.2) := by
    refine Primrec.ite (Primrec.eq.comp hcond (Primrec.const true)) ?_
      (Primrec.snd.comp Primrec.snd)
    exact Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp hτ (Primrec.const []))
  have hrec := Primrec.nat_rec' Primrec.snd (Primrec.const ([] : List (List Bool))) hstep_prim.to₂
  exact hrec.to₂.of_eq fun _ _ ↦ rfl

private lemma enumDistinctU_nodup_and_subset {U : ℕ → Set (List Bool)}
    {step : (ℕ × List Bool) → ℕ → Bool}
    (hspec : ∀ n σ, σ ∈ U n ↔ ∃ t, step (n, σ) t = true) (n m : ℕ) :
    (enumDistinctU step n m).Nodup ∧ ∀ σ ∈ enumDistinctU step n m, σ ∈ U n := by
  induction m with
  | zero => simp [enumDistinctU_zero]
  | succ m ih =>
    rw [enumDistinctU_succ]
    dsimp only [enumDistinctStep]
    split_ifs with hcond
    · rw [Bool.and_eq_true, decide_eq_true_iff] at hcond
      have hnotin : binaryWordEquiv m.unpair.1 ∉ enumDistinctU step n m := by
        intro hmem
        have hlt : (enumDistinctU step n m).findIdx
            (fun x ↦ decide (x = binaryWordEquiv m.unpair.1)) <
            (enumDistinctU step n m).length :=
          List.findIdx_lt_length_of_exists ⟨_, hmem, decide_eq_true rfl⟩
        omega
      refine ⟨List.nodup_append.mpr ⟨ih.1, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩, ?_⟩
      · rw [List.mem_singleton] at hb
        subst hb hab
        exact hnotin ha
      · intro σ hσ
        rw [List.mem_append, List.mem_singleton] at hσ
        rcases hσ with hσ | rfl
        · exact ih.2 σ hσ
        · exact (hspec n _).mpr ⟨m.unpair.2, hcond.1⟩
    · exact ih

private lemma enumDistinctU_mono (step : (ℕ × List Bool) → ℕ → Bool) (n : ℕ)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    enumDistinctU step n m₁ <+: enumDistinctU step n m₂ := by
  induction hm with
  | refl => exact List.prefix_rfl
  | @step m' _ ih =>
    rw [enumDistinctU_succ]
    refine ih.trans ?_
    dsimp only [enumDistinctStep]
    split_ifs
    · exact List.prefix_append _ _
    · exact List.prefix_rfl

private lemma list_length_le_findIdx_of_not_mem {l : List (List Bool)} {σ : List Bool}
    (h : σ ∉ l) : l.length ≤ l.findIdx fun x ↦ decide (x = σ) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.mem_cons, not_or] at h
    have hdec : decide (a = σ) = false := decide_eq_false (Ne.symm h.1)
    rw [List.findIdx_cons, hdec]
    simpa using Nat.succ_le_succ (ih h.2)

private lemma exists_mem_enumDistinctU {U : ℕ → Set (List Bool)}
    {step : (ℕ × List Bool) → ℕ → Bool}
    (hspec : ∀ n σ, σ ∈ U n ↔ ∃ t, step (n, σ) t = true) {n : ℕ} {σ : List Bool}
    (hσ : σ ∈ U n) : ∃ m : ℕ, σ ∈ enumDistinctU step n m := by
  obtain ⟨t, ht⟩ := (hspec n σ).mp hσ
  let s : ℕ := binaryWordEquiv.symm σ
  let m : ℕ := Nat.pair s t
  refine ⟨m + 1, ?_⟩
  rw [enumDistinctU_succ]
  dsimp only [enumDistinctStep]
  by_cases hmem : σ ∈ enumDistinctU step n m
  · split_ifs
    · exact List.mem_append_left _ hmem
    · exact hmem
  · have hτ : binaryWordEquiv m.unpair.1 = σ := by simp [m, s, Nat.unpair_pair]
    have hle : (enumDistinctU step n m).length ≤
        (enumDistinctU step n m).findIdx fun x ↦ decide (x = σ) :=
      list_length_le_findIdx_of_not_mem hmem
    have hcond : (step (n, binaryWordEquiv m.unpair.1) m.unpair.2 &&
        decide ((enumDistinctU step n m).length ≤
          (enumDistinctU step n m).findIdx fun x ↦ decide (x = binaryWordEquiv m.unpair.1))) =
          true := by
      rw [hτ, show m.unpair.2 = t by simp [m, Nat.unpair_pair]]
      simp [ht, hle]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), hτ]
    simp

private lemma length_enumDistinctU_le_card {U : ℕ → Set (List Bool)}
    {step : (ℕ × List Bool) → ℕ → Bool}
    (hspec : ∀ n σ, σ ∈ U n ↔ ∃ t, step (n, σ) t = true) {n : ℕ} (hfin : (U n).Finite)
    (m : ℕ) : (enumDistinctU step n m).length ≤ Nat.card (U n) := by
  have ⟨hnodup, hsub⟩ := enumDistinctU_nodup_and_subset hspec n m
  have hcoe : ((enumDistinctU step n m).toFinset : Set (List Bool)) ⊆ U n := by
    intro σ hσ
    exact hsub σ (List.mem_toFinset.mp (Finset.mem_coe.mp hσ))
  have h1 : (enumDistinctU step n m).length = (enumDistinctU step n m).toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  have : Finite (U n) := hfin.to_subtype
  have h2 : Nat.card ((enumDistinctU step n m).toFinset : Set (List Bool)) ≤ Nat.card (U n) :=
    Nat.card_le_card_of_injective (Set.inclusion hcoe) (Set.inclusion_injective hcoe)
  have h3 : Nat.card ((enumDistinctU step n m).toFinset : Set (List Bool)) =
      (enumDistinctU step n m).toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  omega

/-- If `(U_n)_{n ≥ 1}` is a sequence of uniformly c.e. finite sets with `|U_n| ≤ 2 ^ k_n`, then
there exist constants `c` and `c'` such that for all `n ≥ 1` and `σ ∈ U_n`,
`C(σ) ≤ k_n + 2 * C(n | k_n) + c` and `C(σ) ≤ k_n + 2 * ⌊log₂ n⌋ + c'`. -/
theorem prop_small_ce_sets {U : ℕ → Set (List Bool)}
    (hRE : REPred (fun p : ℕ × List Bool ↦ p.2 ∈ U p.1)) {k : ℕ → ℕ}
    (hfin : ∀ n ≥ 1, (U n).Finite) (hcard : ∀ n ≥ 1, Nat.card (U n) ≤ 2 ^ k n) :
    (∃ c : ℕ, ∀ n ≥ 1, ∀ σ ∈ U n,
      plainComplexity σ ≤ k n + 2 * plainComplexityNatCond n (natAsString (k n)) + c) ∧
    (∃ c' : ℕ, ∀ n ≥ 1, ∀ σ ∈ U n,
      plainComplexity σ ≤ k n + 2 * Nat.log2 n + c') := by
  obtain ⟨step, hstep, hspec⟩ := rePred_iff_exists_primrec₂_bool.mp hRE
  have hspec' : ∀ n σ, σ ∈ U n ↔ ∃ t, step (n, σ) t = true := fun n σ ↦ hspec (n, σ)
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  let parseProg (u : List Bool) : Option (List Bool × List Bool) :=
    (decodeWithIndex u).bind fun ep ↦
      if ep.1 ≤ ep.2.length then some (ep.2.take ep.1, ep.2.drop ep.1) else none
  let splitAndRun (u : List Bool) : Part (ℕ × List Bool) :=
    (Part.ofOption (parseProg u)).bind fun qr ↦
      (univPlainMachine qr.1 (natAsString qr.2.length)).map fun nStr ↦ (nStr.length, qr.2)
  let M : List Bool → List Bool →. List Bool := fun u _ ↦
    (splitAndRun u).bind fun nr ↦
      Nat.rfindOpt fun m ↦ (enumDistinctU step nr.1 m)[ofBits nr.2]?
  have hparse : Primrec parseProg := by
    have hbody : Primrec (fun ep : ℕ × List Bool ↦
        if ep.1 ≤ ep.2.length then some (ep.2.take ep.1, ep.2.drop ep.1) else none) :=
      Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst
          (Primrec.list_length.comp Primrec.snd))
        (Primrec.option_some.comp
          ((Primrec.list_take.comp Primrec.fst Primrec.snd).pair
            (Primrec.list_drop.comp Primrec.fst Primrec.snd)))
        (Primrec.const none)
    exact (Primrec.option_bind primrec_decodeWithIndex (hbody.comp Primrec.snd).to₂).of_eq
      fun _ ↦ rfl
  have hsplit : Partrec splitAndRun := by
    have hopt : Partrec (fun u : List Bool ↦ Part.ofOption (parseProg u)) :=
      hparse.to_comp.ofOption
    have huniv : Partrec₂ (fun (_ : List Bool) (qr : List Bool × List Bool) ↦
        (univPlainMachine qr.1 (natAsString qr.2.length)).map fun nStr ↦ (nStr.length, qr.2)) := by
      have hrun : Partrec (fun p : List Bool × (List Bool × List Bool) ↦
          univPlainMachine p.2.1 (natAsString p.2.2.length)) :=
        Partrec₂.comp hU (Computable.fst.comp Computable.snd)
          (computable_natAsString.comp (Primrec.list_length.to_comp.comp
            (Computable.snd.comp Computable.snd)))
      have hout : Computable₂ (fun (p : List Bool × (List Bool × List Bool)) (nStr : List Bool) ↦
          (nStr.length, p.2.2)) :=
        ((Primrec.list_length.to_comp.comp Computable.snd).pair
          (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
      exact (hrun.map hout).to₂
    exact hopt.bind huniv
  have hlookup : Partrec₂ (fun (_ : List Bool × List Bool) (nr : ℕ × List Bool) ↦
      Nat.rfindOpt fun m ↦ (enumDistinctU step nr.1 m)[ofBits nr.2]?) := by
    have henum : Primrec₂ (enumDistinctU step) := primrec₂_enumDistinctU hstep
    have hopt : Primrec₂ (fun (a : (List Bool × List Bool) × (ℕ × List Bool)) (m : ℕ) ↦
        (enumDistinctU step a.2.1 m)[ofBits a.2.2]?) := by
      have hlist : Primrec (fun p : ((List Bool × List Bool) × (ℕ × List Bool)) × ℕ ↦
          enumDistinctU step p.1.2.1 p.2) :=
        henum.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
      have hidx : Primrec (fun p : ((List Bool × List Bool) × (ℕ × List Bool)) × ℕ ↦
          ofBits p.1.2.2) :=
        primrec_ofBits.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      exact (Primrec.list_getElem?.comp hlist hidx).to₂
    exact (Partrec.rfindOpt hopt.to_comp).to₂
  have hM : IsPlainMachine M :=
    isPlainMachine_iff.mpr ((hsplit.comp Computable.fst).bind hlookup)
  obtain ⟨cM, hcM⟩ := plainComplexity_le_of_isPlainMachine hM
  have hfirst : ∃ c : ℕ, ∀ n ≥ 1, ∀ σ ∈ U n,
      plainComplexity σ ≤ k n + 2 * plainComplexityNatCond n (natAsString (k n)) + c := by
    refine ⟨cM + 1, fun n hn σ hσ ↦ ?_⟩
    obtain ⟨m₀, hm₀⟩ := exists_mem_enumDistinctU hspec' hσ
    obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hm₀
    have hidx_card : idx < Nat.card (U n) :=
      hidx_lt.trans_le (length_enumDistinctU_le_card hspec' (hfin n hn) m₀)
    have hidx_pow : idx < 2 ^ k n := hidx_card.trans_le (hcard n hn)
    obtain ⟨q, hqlen, hqmem⟩ :=
      exists_prog_plainComplexityCond (natAsString n) (natAsString (k n))
    let r : List Bool := padBits (k n) idx
    have hrlen : r.length = k n := length_padBits (k n) idx
    have hof : ofBits r = idx := ofBits_padBits_of_lt hidx_pow
    let u : List Bool := encodeWithIndex q.length (q ++ r)
    have hilen : q.length ≤ (q ++ r).length := by simp
    have hparse_u : parseProg u = some (q, r) := by
      simp only [parseProg, u, decodeWithIndex_encodeWithIndex, Option.bind_some]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hilen h)]
      simp
    have humem : σ ∈ M u [] := by
      simp only [M, splitAndRun, Part.mem_bind_iff, Part.mem_ofOption, Part.mem_map_iff]
      refine ⟨(n, r), ⟨(q, r), hparse_u, natAsString n, ?_, ?_⟩, ?_⟩
      · simpa [hrlen] using hqmem
      · simp [length_natAsString]
      · have hm₀_some : (enumDistinctU step n m₀)[ofBits r]? = some σ := by
          rw [hof]
          exact (List.getElem?_eq_getElem hidx_lt).trans (congrArg some hget)
        have hdom : (Nat.rfindOpt fun m ↦ (enumDistinctU step n m)[ofBits r]?).Dom :=
          Nat.rfindOpt_dom.mpr ⟨m₀, σ, hm₀_some⟩
        obtain ⟨m', hm'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
        have hidx'_lt : ofBits r < (enumDistinctU step n m').length :=
          (List.getElem?_eq_some_iff.mp hm').1
        have hidx₀_lt : ofBits r < (enumDistinctU step n m₀).length := by
          rw [hof]; exact hidx_lt
        have heq_σ :
            (Nat.rfindOpt fun m ↦ (enumDistinctU step n m)[ofBits r]?).get hdom = σ := by
          rcases le_total m' m₀ with hle | hle
          · obtain ⟨tail, htail⟩ := enumDistinctU_mono step n hle
            have h1 := List.getElem?_append_left hidx'_lt (l₂ := tail)
            rw [htail, hm₀_some, hm'] at h1
            exact Option.some.inj h1.symm
          · obtain ⟨tail, htail⟩ := enumDistinctU_mono step n hle
            have h1 := List.getElem?_append_left hidx₀_lt (l₂ := tail)
            rw [htail, hm', hm₀_some] at h1
            exact Option.some.inj h1
        exact heq_σ ▸ Part.get_mem hdom
    have hle := hcM u σ humem
    have hulen : u.length = k n + 2 * plainComplexityNatCond n (natAsString (k n)) + 1 := by
      rw [plainComplexityNatCond_def]
      simp only [u, length_encodeWithIndex, List.length_append, hqlen, hrlen]
      omega
    omega
  refine ⟨hfirst, ?_⟩
  obtain ⟨c₁, hc₁⟩ := hfirst
  obtain ⟨c₂, hc₂⟩ := plainComplexityCond_le_plainComplexity
  obtain ⟨c₃, hc₃⟩ := plainComplexityNat_le_log2
  refine ⟨c₁ + 2 * (c₂ + c₃), fun n hn σ hσ ↦ ?_⟩
  have h1 := hc₁ n hn σ hσ
  have h2 := hc₂ (natAsString n) (natAsString (k n))
  have h3 := hc₃ n
  rw [plainComplexityNat_def] at h3
  rw [plainComplexityNatCond_def] at h1
  omega

end SmallCESets

section PaddingShiftAndRemarks

/-- Kolmogorov program-padding lemma: there exists `a : ℕ` such that whenever `C(x | y) ≤ k'`,
there exists a universal plain-machine program `q` for `x` given `y` whose length lies in
`[k', k' + a]`. -/
theorem exists_padding_const_plainComplexity :
    ∃ a : ℕ, ∀ x y : List Bool, ∀ k' : ℕ, plainComplexityCond x y ≤ k' →
      ∃ q : List Bool, k' ≤ q.length ∧ q.length ≤ k' + a ∧ x ∈ univPlainMachine q y := by
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  let M : List Bool → List Bool →. List Bool := fun u y ↦
    (Part.ofOption (decodeWithIndex u)).bind fun tp ↦ univPlainMachine tp.2 y
  have hM : IsPlainMachine M := by
    have hdec : Partrec (fun uy : List Bool × List Bool ↦ Part.ofOption (decodeWithIndex uy.1)) :=
      (primrec_decodeWithIndex.to_comp.comp Computable.fst).ofOption
    refine isPlainMachine_iff.mpr (hdec.bind ?_)
    exact Partrec₂.comp hU (Computable.snd.comp Computable.snd)
      (Computable.snd.comp Computable.fst)
  obtain ⟨π, hπ⟩ := universal_univPlainMachine hM
  let a : ℕ := π.length + 1
  refine ⟨a, fun x y k' hk' ↦ ?_⟩
  obtain ⟨p, hplen, hpmem⟩ := exists_prog_plainComplexityCond x y
  have hpk : p.length ≤ k' := hplen.symm ▸ hk'
  by_cases hshort : k' ≤ p.length + a
  · refine ⟨π ++ encodeWithIndex 0 p, ?_, ?_, ?_⟩
    · simp only [List.length_append, length_encodeWithIndex, zero_add]
      have hlen0 : (encodeWithIndex 0 p).length = 1 + p.length := length_encodeWithIndex 0 p
      omega
    · simp only [List.length_append, length_encodeWithIndex, zero_add, a]
      omega
    · rw [hπ]
      simp [M, hpmem]
  · push Not at hshort
    let t : ℕ := k' - (p.length + a)
    refine ⟨π ++ encodeWithIndex t p, ?_, ?_, ?_⟩
    · simp only [List.length_append, length_encodeWithIndex, a, t]; omega
    · simp only [List.length_append, length_encodeWithIndex, a, t]; omega
    · rw [hπ]
      simp [M, hpmem]

/-- Information conservation for any finite family of partial computable functions
`Γ : Fin k → List Bool →. List Bool`: there is a uniform constant `c` such that
`C(τ) ≤ C(σ) + c` whenever `τ ∈ Γ i σ`. -/
theorem plainComplexity_partrec_family_le {k : ℕ} {Γ : Fin k → List Bool →. List Bool}
    (hΓ : ∀ i : Fin k, Partrec (Γ i)) :
    ∃ c : ℕ, ∀ (i : Fin k) (σ τ : List Bool), τ ∈ Γ i σ →
      plainComplexity τ ≤ plainComplexity σ + c := by
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hc : ∀ i : Fin k, ∃ ci : ℕ, ∀ σ τ : List Bool, τ ∈ Γ i σ →
      plainComplexity τ ≤ plainComplexity σ + ci := by
    intro i
    let Mi : List Bool → List Bool →. List Bool := fun p _ ↦
      (univPlainMachine p []).bind (Γ i)
    have hMi : IsPlainMachine Mi := by
      have hrun : Partrec (fun py : List Bool × List Bool ↦ univPlainMachine py.1 []) :=
        Partrec₂.comp hU Computable.fst (Computable.const [])
      exact isPlainMachine_iff.mpr (hrun.bind ((hΓ i).comp Computable.snd))
    obtain ⟨ci, hci⟩ := plainComplexity_le_of_isPlainMachine hMi
    refine ⟨ci, fun σ τ hτ ↦ ?_⟩
    obtain ⟨p, hplen, hpmem⟩ := exists_prog_plainComplexity σ
    have hmem : τ ∈ Mi p [] := Part.mem_bind_iff.mpr ⟨σ, hpmem, hτ⟩
    have hle := hci p τ hmem
    omega
  choose cs hcs using hc
  refine ⟨Finset.sup Finset.univ cs, fun i σ τ hτ ↦ ?_⟩
  exact (hcs i σ τ hτ).trans (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ i)) _)

/-- Shift-interpolation path of length `m` from `0^m` to `w`: `shiftPrefix w j` has `m - j`
leading `false` bits followed by the `j`-bit prefix of `w`. -/
def shiftPrefix (w : List Bool) (j : ℕ) : List Bool :=
  List.replicate (w.length - j) false ++ w.take j

/-- Definitional unfolding for `shiftPrefix`. -/
theorem shiftPrefix_def (w : List Bool) (j : ℕ) :
    shiftPrefix w j = List.replicate (w.length - j) false ++ w.take j := by rfl

lemma length_shiftPrefix (w : List Bool) {j : ℕ} (hj : j ≤ w.length) :
    (shiftPrefix w j).length = w.length := by
  simp [shiftPrefix, List.length_take_of_le hj]
  omega

@[simp] lemma shiftPrefix_zero (w : List Bool) :
    shiftPrefix w 0 = List.replicate w.length false := by
  simp [shiftPrefix]

@[simp] lemma shiftPrefix_length (w : List Bool) : shiftPrefix w w.length = w := by
  simp [shiftPrefix]

lemma shiftPrefix_succ (w : List Bool) {j : ℕ} (hj : j < w.length) :
    shiftPrefix w (j + 1) = (shiftPrefix w j).tail ++ [w[j]] := by
  dsimp only [shiftPrefix]
  have hlen : w.length - j = (w.length - (j + 1)) + 1 := by omega
  rw [hlen, List.replicate_succ, List.cons_append, List.tail_cons,
    List.take_succ_eq_append_getElem hj, List.append_assoc]

/-- Shift-bit discrete intermediate value property: plain complexity changes by at most a uniform
constant `c_shift` under `(x, b) ↦ x.tail ++ [b]`, allowing interpolation to within `c_shift` of
any target complexity `T` between `C(0^m)` and `C(w)`. -/
theorem exists_length_eq_plainComplexity_between :
    ∃ c_shift : ℕ, ∀ (m T : ℕ) (w : List Bool), w.length = m →
      plainComplexity (List.replicate m false) ≤ T → T ≤ plainComplexity w →
      ∃ σ : List Bool, σ.length = m ∧ T ≤ plainComplexity σ ∧ plainComplexity σ ≤ T + c_shift := by
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  let M : List Bool → List Bool →. List Bool := fun u _ ↦
    match u with
    | [] => Part.none
    | b :: p => (univPlainMachine p []).map fun x ↦ x.tail ++ [b]
  have hM : IsPlainMachine M := by
    have hbody : Partrec (fun py : List Bool × List Bool ↦
        (Part.ofOption py.1.head?).bind fun b ↦
          (univPlainMachine py.1.tail []).map fun x ↦ x.tail ++ [b]) := by
      have hrun : Partrec (fun a : (List Bool × List Bool) × Bool ↦
          univPlainMachine a.1.1.tail []) :=
        Partrec₂.comp hU (Primrec.list_tail.to_comp.comp (Computable.fst.comp Computable.fst))
          (Computable.const [])
      have hout : Computable₂ (fun (a : (List Bool × List Bool) × Bool) (x : List Bool) ↦
          x.tail ++ [a.2]) :=
        (Primrec.list_append.to_comp.comp (Primrec.list_tail.to_comp.comp Computable.snd)
          (Primrec.list_cons.to_comp.comp (Computable.snd.comp Computable.fst)
            (Computable.const []))).to₂
      exact (Primrec.list_head?.to_comp.comp Computable.fst).ofOption.bind (hrun.map hout)
    exact isPlainMachine_iff.mpr (hbody.of_eq fun ⟨u, _⟩ ↦ by cases u <;> simp [M])
  obtain ⟨cM, hcM⟩ := plainComplexity_le_of_isPlainMachine hM
  refine ⟨cM + 1, fun m T w hwm h0 hW ↦ ?_⟩
  have hstep : ∀ x : List Bool, ∀ b : Bool,
      plainComplexity (x.tail ++ [b]) ≤ plainComplexity x + (cM + 1) := by
    intro x b
    obtain ⟨p, hplen, hpmem⟩ := exists_prog_plainComplexity x
    have hmem : x.tail ++ [b] ∈ M (b :: p) [] := by
      simp only [M, Part.mem_map_iff]
      exact ⟨x, hpmem, rfl⟩
    have hle := hcM (b :: p) (x.tail ++ [b]) hmem
    simp only [List.length_cons, hplen] at hle
    omega
  have hex : ∃ j : ℕ, j ≤ w.length ∧ T ≤ plainComplexity (shiftPrefix w j) :=
    ⟨w.length, le_rfl, by simpa⟩
  let j₀ : ℕ := Nat.find hex
  have hj₀_spec : j₀ ≤ w.length ∧ T ≤ plainComplexity (shiftPrefix w j₀) := Nat.find_spec hex
  refine ⟨shiftPrefix w j₀, ?_, hj₀_spec.2, ?_⟩
  · rw [length_shiftPrefix w hj₀_spec.1, hwm]
  · cases hj₀ : j₀ with
    | zero =>
      have hsp : shiftPrefix w 0 = List.replicate m false := by rw [shiftPrefix_zero, hwm]
      rw [hj₀] at hj₀_spec
      rw [hsp]
      omega
    | succ j =>
      have hj_lt : j < w.length := by omega
      have hmin : ¬ (j ≤ w.length ∧ T ≤ plainComplexity (shiftPrefix w j)) :=
        Nat.find_min hex (by omega)
      have hj_lt_T : plainComplexity (shiftPrefix w j) < T := by
        by_contra hge
        exact hmin ⟨hj_lt.le, by omega⟩
      have hs : plainComplexity ((shiftPrefix w j).tail ++ [w[j]]) ≤
          plainComplexity (shiftPrefix w j) + (cM + 1) :=
        hstep (shiftPrefix w j) w[j]
      rw [← shiftPrefix_succ w hj_lt] at hs
      have hsub : plainComplexity (shiftPrefix w j₀) = plainComplexity (shiftPrefix w (j + 1)) := by
        rw [hj₀]
      omega

lemma exists_nat_two_pow_linear_dom (A : ℝ) (hA : 0 < A) (B : ℝ) :
    ∃ K : ℕ, ∀ k ≥ K, (k : ℝ) + B ≤ A * ((2 ^ k : ℕ) : ℝ) := by
  have hsq : ∀ k : ℕ, k * (k + 1) ≤ 2 * 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases k with _ | _ | k
      · simp
      · simp
      · have h3 : k + 3 ≤ 2 ^ (k + 2) := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k + 2))
        calc (k + 1 + 1 + 1) * (k + 1 + 1 + 1 + 1)
            = (k + 1 + 1) * (k + 1 + 1 + 1) + 2 * (k + 3) := by ring
          _ ≤ 2 * 2 ^ (k + 1 + 1) + 2 * 2 ^ (k + 2) := Nat.add_le_add ih (Nat.mul_le_mul_left 2 h3)
          _ = 2 * 2 ^ (k + 1 + 1 + 1) := by ring
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4 / A) + 2 * |B| + 2)
  refine ⟨N₀, fun k hk ↦ ?_⟩
  have hkR : (N₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_gt : (4 / A) + 2 * |B| + 2 < (k : ℝ) := lt_of_lt_of_le hN₀ hkR
  have hmulA : 4 < A * (k : ℝ) := by
    have h1 : 4 / A < (k : ℝ) := by linarith [abs_nonneg B]
    have := mul_lt_mul_of_pos_left h1 hA
    rwa [mul_div_cancel₀ 4 hA.ne'] at this
  have hsqR : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hsq k
  have hB1 : 2 * B ≤ (k : ℝ) := by
    have := le_abs_self B
    have : (0 : ℝ) < 4 / A := by positivity
    linarith
  have h3k : 3 * (k : ℝ) ≤ A * (k : ℝ) * ((k : ℝ) + 1) := by
    have hAk_ge : (4 : ℝ) ≤ A * (k : ℝ) := hmulA.le
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
      have : (0 : ℝ) < 4 / A := by positivity
      linarith [abs_nonneg B]
    calc 3 * (k : ℝ) ≤ 4 * ((k : ℝ) + 1) := by linarith
      _ ≤ (A * (k : ℝ)) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hAk_ge (by linarith)
  have hcomb : 2 * ((k : ℝ) + B) ≤ 2 * A * ((2 ^ k : ℕ) : ℝ) :=
    calc 2 * ((k : ℝ) + B) ≤ 3 * (k : ℝ) := by linarith
      _ ≤ A * (k : ℝ) * ((k : ℝ) + 1) := h3k
      _ = A * ((k : ℝ) * ((k : ℝ) + 1)) := by ring
      _ ≤ A * (2 * ((2 ^ k : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hsqR hA.le
      _ = 2 * A * ((2 ^ k : ℕ) : ℝ) := by ring
  linarith

/-- Information-conservation input-length lower bound for partial extractors: if `α ∈ (0, 1)`,
`f : ℕ → ℕ` is injective, and `Γ : Fin k → List Bool →. List Bool` is a family of partial
computable functions extracting complexity at least `β * n - d` on inputs of length `f n` having
complexity at least `α * f n + d`, then `(β / α) * n - O(1) ≤ f n` for all `n`. -/
theorem rem_lb2 {k : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℕ → ℕ} {Γ : Fin k → List Bool →. List Bool} {d : ℕ}
    (hinj : Function.Injective f) (hΓ : ∀ i : Fin k, Partrec (Γ i))
    (hspec : ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
      (∀ (i : Fin k) (τ : List Bool), τ ∈ Γ i σ → τ.length = n) ∧
      (α * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
        ∃ (i : Fin k) (τ : List Bool), τ ∈ Γ i σ ∧
          β * (τ.length : ℝ) - (d : ℝ) ≤ (plainComplexity τ : ℝ))) :
    ∃ C : ℝ, ∀ n : ℕ, (β / α) * (n : ℝ) - C ≤ (f n : ℝ) := by
  obtain ⟨c_shift, hc_shift⟩ := exists_length_eq_plainComplexity_between
  obtain ⟨c_cons, hc_cons⟩ := plainComplexity_partrec_family_le hΓ
  obtain ⟨c_zero, hc_zero⟩ := plainComplexityNat_le_log2
  obtain ⟨K, hK⟩ := exists_nat_two_pow_linear_dom α hα0 (c_zero : ℝ)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (((d : ℝ) + 1) / (1 - α))
  let M₀ : ℕ := max (2 ^ K) (max M₂ 1)
  have hM₀ : ∀ m ≥ M₀,
      (Nat.log2 m + c_zero : ℝ) ≤ α * (m : ℝ) + (d : ℝ) ∧ α * (m : ℝ) + (d : ℝ) + 1 ≤ (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (le_max_right M₂ 1).trans ((le_max_right (2 ^ K) _).trans hm)
    have h2K : 2 ^ K ≤ m := (le_max_left (2 ^ K) _).trans hm
    have hlogK : K ≤ Nat.log2 m := (Nat.le_log2 (by omega)).mpr h2K
    have hlin := hK (Nat.log2 m) hlogK
    have hpow_le : ((2 ^ Nat.log2 m : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.log2_self_le (by omega)
    have h1 : (Nat.log2 m : ℝ) + c_zero ≤ α * (m : ℝ) + (d : ℝ) := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    have hlt2 : ((d : ℝ) + 1) / (1 - α) < (m : ℝ) :=
      hM₂.trans_le (by exact_mod_cast (le_max_left M₂ 1).trans ((le_max_right (2 ^ K) _).trans hm))
    have h2 : α * (m : ℝ) + (d : ℝ) + 1 ≤ (m : ℝ) := by
      have hmul := (div_lt_iff₀ (sub_pos.mpr hα1)).mp hlt2
      linarith
    exact ⟨h1, h2⟩
  have hfin : {n : ℕ | f n < M₀}.Finite := (Set.finite_lt_nat M₀).preimage hinj.injOn
  obtain ⟨B_bnd, hB_bnd⟩ := hfin.bddAbove
  let N₀ : ℕ := B_bnd + 1
  have hN₀ : ∀ n ≥ N₀, M₀ ≤ f n := by
    intro n hn
    by_contra hlt
    push Not at hlt
    have hle : n ≤ B_bnd := hB_bnd hlt
    omega
  let K_const : ℝ := (2 * (d : ℝ) + 1 + (c_shift : ℝ) + (c_cons : ℝ)) / α
  let B_fin : ℝ := ∑ n ∈ Finset.range N₀, |(β / α) * (n : ℝ) - (f n : ℝ)|
  refine ⟨max K_const B_fin, fun n ↦ ?_⟩
  by_cases hn : n < N₀
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn
    have hle : |(β / α) * (n : ℝ) - (f n : ℝ)| ≤ B_fin :=
      Finset.single_le_sum (f := fun i : ℕ ↦ |(β / α) * (i : ℝ) - (f i : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) hmem
    have h1 : (β / α) * (n : ℝ) - (f n : ℝ) ≤ B_fin := (abs_le.mp hle).2
    linarith [le_max_right K_const B_fin]
  · push Not at hn
    have hm : M₀ ≤ f n := hN₀ n hn
    obtain ⟨h0_le, hlen_ge⟩ := hM₀ (f n) hm
    let T : ℕ := Nat.ceil (α * (f n : ℝ) + (d : ℝ))
    have hT_nn : 0 ≤ α * (f n : ℝ) + (d : ℝ) := by positivity
    have hT_ge : α * (f n : ℝ) + (d : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
    have hT_lt : (T : ℝ) < α * (f n : ℝ) + (d : ℝ) + 1 := Nat.ceil_lt_add_one hT_nn
    have h0_T : plainComplexity (List.replicate (f n) false) ≤ T := by
      have h0_nat : plainComplexity (List.replicate (f n) false) ≤ Nat.log2 (f n) + c_zero := by
        simpa [plainComplexityNat_def, natAsString_def] using hc_zero (f n)
      have h1 : (plainComplexity (List.replicate (f n) false) : ℝ) ≤ Nat.log2 (f n) + c_zero := by
        exact_mod_cast h0_nat
      exact_mod_cast h1.trans (h0_le.trans hT_ge)
    obtain ⟨w, hwlen, hwC⟩ := exists_length_eq_and_le_plainComplexity (f n)
    have hT_w : T ≤ plainComplexity w := by
      have h1 : (T : ℝ) ≤ (f n : ℝ) := hT_lt.le.trans hlen_ge
      have h2 : ((f n : ℝ)) ≤ (plainComplexity w : ℝ) := by exact_mod_cast hwC
      exact_mod_cast h1.trans h2
    obtain ⟨σ, hσlen, hσ_ge, hσ_le⟩ := hc_shift (f n) T w hwlen h0_T hT_w
    obtain ⟨hlenΓ, himp⟩ := hspec n σ hσlen
    have hCσ : α * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) := by
      rw [hσlen]
      exact hT_ge.trans (by exact_mod_cast hσ_ge)
    obtain ⟨i, τ, hτ, hτC⟩ := himp hCσ
    have hτlen : τ.length = n := hlenΓ i τ hτ
    have hcons : (plainComplexity τ : ℝ) ≤ (plainComplexity σ : ℝ) + (c_cons : ℝ) := by
      exact_mod_cast hc_cons i σ τ hτ
    have hσ_upper : (plainComplexity σ : ℝ) ≤ α * (f n : ℝ) + (d : ℝ) + 1 + (c_shift : ℝ) := by
      have h1 : (plainComplexity σ : ℝ) ≤ (T : ℝ) + (c_shift : ℝ) := by exact_mod_cast hσ_le
      linarith
    rw [hτlen] at hτC
    have hcomb : β * (n : ℝ) - α * (f n : ℝ) ≤ 2 * (d : ℝ) + 1 + (c_shift : ℝ) + (c_cons : ℝ) := by
      linarith
    have hdiv : (β / α) * (n : ℝ) - (f n : ℝ) ≤ K_const := by
      rw [show (β / α) * (n : ℝ) - (f n : ℝ) = (β * (n : ℝ) - α * (f n : ℝ)) / α by
        field_simp [hα0.ne']]
      exact div_le_div_of_nonneg_right hcomb hα0.le
    linarith [le_max_left K_const B_fin]

/-- Information-conservation input-length lower bound for total extractors: if `α ∈ (0, 1)`,
`f : ℕ → ℕ` is injective, and `Γ : Fin k → List Bool → List Bool` is a family of total computable
functions extracting complexity at least `β * n - d` on inputs of length `f n` having complexity at
least `α * f n + d`, then `(β / α) * n - O(1) ≤ f n` for all `n`. -/
theorem rem_lower_bound_for_f {k : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℕ → ℕ} {Γ : Fin k → List Bool → List Bool} {d : ℕ}
    (hinj : Function.Injective f) (hΓ : ∀ i : Fin k, Computable (Γ i))
    (hspec : ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
      (∀ i : Fin k, (Γ i σ).length = n) ∧
      (α * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
        ∃ i : Fin k, β * ((Γ i σ).length : ℝ) - (d : ℝ) ≤ (plainComplexity (Γ i σ) : ℝ))) :
    ∃ C : ℝ, ∀ n : ℕ, (β / α) * (n : ℝ) - C ≤ (f n : ℝ) := by
  refine rem_lb2 hα0 hα1 hinj (fun i ↦ (hΓ i).partrec) (d := d)
    fun n σ hlen ↦ ?_
  obtain ⟨hlenΓ, himp⟩ := hspec n σ hlen
  refine ⟨fun i τ hτ ↦ (Part.mem_some_iff.mp hτ) ▸ hlenΓ i, fun hC ↦ ?_⟩
  obtain ⟨i, hi⟩ := himp hC
  exact ⟨i, Γ i σ, Part.mem_some _, hi⟩

end PaddingShiftAndRemarks

end Papers.arxiv_1806_05936

end
