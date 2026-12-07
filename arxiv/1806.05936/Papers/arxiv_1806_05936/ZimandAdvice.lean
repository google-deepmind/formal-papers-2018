module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bienvenu, Barbara F. Csima, Matthew
   Harrison-Trainor, "Optimal bounds for single-source Kolmogorov extractors", arXiv:1806.05936v2,
   https://arxiv.org/abs/1806.05936. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_05936.UnboundedAdvice

import Papers.arxiv_1806_05936.KolmogorovPrelims
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.KolmogorovComplexity.Invariance
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import PaperLib.Computability.Primrec.NormalForm
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Zimand's Unbounded-Advice Extractor Bound and Asymptotic Loss

This module proves the exact `- d`-free conclusion of Zimand's unbounded-advice theorem
(Theorem 5.2 of `arXiv:1806.05936v2`, `dimension_extractors_6.tex` lines 1099–1104) together with
its asymptotic `n - o(n)` consequence:

- `Papers.arxiv_1806_05936.plainComplexity_pos`: every binary word has plain Kolmogorov complexity
  at least `1` under `univPlainMachine`.
- `Papers.arxiv_1806_05936.card_length_eq_plainComplexity_lt_le`: at most `2 ^ (n - 1)` strings of
  length `n ≥ 1` have plain complexity strictly below `n`.
- `Papers.arxiv_1806_05936.thm_zimand_unbounded_advice`: Theorem 5.2 with exact lower bound
  `(n : ℝ) - (f n : ℝ) / 2 ^ (h n / 2) ≤ plainComplexity (E x a)` (zero `- d` slack).
- `Papers.arxiv_1806_05936.cor_unbounded_advice_littleO`: asymptotic `o(n)` bounds for both
  `(f n - n) / 2 ^ (h n) + d` (under `log (f n / n) = o(h n)` alone) and `f n / 2 ^ (h n / 2)`
  (when `h n → ∞`).
- `Papers.arxiv_1806_05936.thm_zimand_unbounded_advice_littleO`: direct extractor consequence
  `C(E(x, a)) ≥ n - g(n)` with `g(n) = o(n)` under `log (f n / n) = o(h n)` alone.
- `Papers.arxiv_1806_05936.erratum_zimand_littleO_bounded_h`: witness (`f n = n`, `h n = 0`)
  showing the formula `f(n) / 2 ^ (h(n) / 2)` itself is not `o(n)` unless `h(n) → ∞`.

## Source correspondence

- `dimension_extractors_6.tex`, Section 5, Theorem 5.2 (Zimand,
  lines 1099–1104).
- Adapted from `arXiv:1806.05936v2`.

## Formalization Notes

- Theorem 5.2 (lines 1099–1101) omits injectivity of `n ↦ (f n, h n)` (required for any
  well-typed output-length function `|E(x, a)| = n`, see `injective_pair_of_advice_length`). The
  printed formula `f(n) / 2 ^ (h(n) / 2)` is `o(n)` only when `h(n) → ∞`
  (`erratum_zimand_littleO_bounded_h`), whereas the complexity conclusion `C(E(x, a)) ≥ n - o(n)`
  holds under `log(f(n)/n) = o(h(n))` alone via `thm_unbounded_advice`
  (`thm_zimand_unbounded_advice_littleO`).
-/

public section

namespace Papers.arxiv_1806_05936

open Asymptotics Computability Filter
open scoped Finset

section ZimandCounting

/-- Every binary word has plain Kolmogorov complexity at least `1` under `univPlainMachine`. -/
lemma plainComplexity_pos (y : List Bool) : 1 ≤ plainComplexity y := by
  obtain ⟨p, hplen, hpmem⟩ := exists_prog_plainComplexity y
  have hp_pos : 0 < p.length := List.length_pos_iff.mpr (ne_nil_of_mem_univPlainMachine hpmem)
  omega

private lemma length_wordsOfLength_zim (m : ℕ) : (wordsOfLength m).length = 2 ^ m := by
  induction m with
  | zero => simp [wordsOfLength_zero]
  | succ m ih =>
    rw [wordsOfLength_succ, List.length_append, List.length_map, List.length_map, ih]; ring

private lemma card_biUnion_wordsOfLength_lt (m : ℕ) :
    #((Finset.range m).biUnion fun i ↦ (wordsOfLength i).toFinset) = 2 ^ m - 1 := by
  rw [Finset.card_biUnion]
  · have hcard : ∀ i : ℕ, #(wordsOfLength i).toFinset = 2 ^ i := fun i ↦ by
      rw [List.toFinset_card_of_nodup (nodup_wordsOfLength i), length_wordsOfLength_zim]
    rw [Finset.sum_congr rfl fun i _ ↦ hcard i]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun w hwi hwj ↦ hij <|
      (mem_wordsOfLength.mp (List.mem_toFinset.mp hwi)).symm.trans
        (mem_wordsOfLength.mp (List.mem_toFinset.mp hwj))

/-- For `n ≥ 1`, any finite set of length-`n` binary words each having plain complexity strictly
below `n` has cardinality at most `2 ^ (n - 1)`. -/
lemma card_length_eq_plainComplexity_lt_le {n : ℕ} (hn : 1 ≤ n) {S : Finset (List Bool)}
    (hS : ∀ y ∈ S, y.length = n ∧ plainComplexity y < n) : #S ≤ 2 ^ (n - 1) := by
  classical
  let S' : Finset (List Bool) := S.erase (natAsString n)
  let P : Finset (List Bool) := (Finset.range (n - 1)).biUnion fun i ↦ (wordsOfLength i).toFinset
  have hprog : ∀ y : S', ∃ q : List Bool, q.length < n - 1 ∧ y.1 ∈ rawUnivPlain q [] := by
    intro ⟨y, hy⟩
    have hyS : y ∈ S := Finset.mem_of_mem_erase hy
    have hy_ne : y ≠ natAsString n := Finset.ne_of_mem_erase hy
    obtain ⟨hylen, hyC⟩ := hS y hyS
    obtain ⟨p, hplen, hpmem⟩ := exists_prog_plainComplexity y
    have hp_ne : p ≠ [] := ne_nil_of_mem_univPlainMachine hpmem
    rw [← List.cons_head_tail hp_ne] at hpmem
    cases hb : p.head hp_ne
    · exfalso
      rw [hb, univPlainMachine_false_cons, Part.mem_map_iff] at hpmem
      obtain ⟨z, _, hz_eq⟩ := hpmem
      have hzn : z.length = n := by
        have := congrArg List.length hz_eq
        rwa [length_natAsString, hylen] at this
      exact hy_ne (hz_eq.symm.trans (congrArg natAsString hzn))
    · rw [hb, univPlainMachine_true_cons] at hpmem
      have htail_lt : p.tail.length < n - 1 := by
        have hp_pos : 0 < p.length := List.length_pos_iff.mpr hp_ne
        rw [List.length_tail]
        omega
      exact ⟨p.tail, htail_lt, hpmem⟩
  let toProg : S' → {q : List Bool // q ∈ P} := fun y ↦
    let q := Classical.choose (hprog y)
    have hq := Classical.choose_spec (hprog y)
    ⟨q, Finset.mem_biUnion.mpr ⟨q.length, Finset.mem_range.mpr hq.1,
      List.mem_toFinset.mpr (mem_wordsOfLength.mpr rfl)⟩⟩
  have htoProg_inj : Function.Injective toProg := fun y₁ y₂ heq ↦ Subtype.ext <| by
    have hq_eq : Classical.choose (hprog y₁) = Classical.choose (hprog y₂) :=
      congrArg Subtype.val heq
    have hm1 := (Classical.choose_spec (hprog y₁)).2
    have hm2 := hq_eq ▸ (Classical.choose_spec (hprog y₂)).2
    exact Part.mem_unique hm1 hm2
  have hcard_S' : #S' ≤ #P := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective toProg htoProg_inj
  rw [card_biUnion_wordsOfLength_lt] at hcard_S'
  have hpow_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by norm_num)
  by_cases hmem : natAsString n ∈ S
  · have her : #S' = #S - 1 := Finset.card_erase_of_mem hmem
    have hpos : 1 ≤ #S := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  · have hS'_eq : S' = S := Finset.erase_eq_of_notMem hmem
    rw [hS'_eq] at hcard_S'
    omega

end ZimandCounting

section ZimandTheorem

private lemma plainComplexityNatCond_add_six_le :
    ∃ c : ℕ, ∀ n : ℕ, plainComplexityNatCond n (natAsString (n + 6)) ≤ c := by
  classical
  let M : List Bool → List Bool →. List Bool := fun _ y ↦ Part.some (y.drop 6)
  have hM : IsPlainMachine M := isPlainMachine_iff.mpr
    ((Primrec.list_drop.comp (Primrec.const 6) Primrec.snd).to_comp.partrec)
  obtain ⟨π, hπ⟩ := universal_univPlainMachine hM
  refine ⟨π.length, fun n ↦ ?_⟩
  rw [plainComplexityNatCond_def, plainComplexityCond_def]
  refine Nat.find_min' _ ⟨π, by simp, ?_⟩
  have h1 := hπ [] (natAsString (n + 6))
  simp only [List.append_nil, M] at h1
  rw [h1]; simp [natAsString_def, List.drop_replicate]

private lemma zimand_low_nat_iff (f h : ℕ → ℕ) (n m : ℕ) :
    (m : ℝ) < (n : ℝ) - (f n : ℝ) / (2 : ℝ) ^ ((h n : ℝ) / 2) ↔
      m < n ∧ f n ^ 2 < (n - m) ^ 2 * 2 ^ h n := by
  set R : ℝ := (2 : ℝ) ^ ((h n : ℝ) / 2)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hR_sq : R ^ 2 = ((2 ^ h n : ℕ) : ℝ) := by
    dsimp [R]
    rw [sq, ← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast,
      Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · intro hlt
    have hdiv_lt : (f n : ℝ) / R < (n : ℝ) - (m : ℝ) := by linarith
    have hmul_lt : (f n : ℝ) < ((n : ℝ) - (m : ℝ)) * R := (div_lt_iff₀ hR_pos).mp hdiv_lt
    have hnm_pos : 0 < (n : ℝ) - (m : ℝ) := by
      have hfn_nn : (0 : ℝ) ≤ (f n : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmn : m < n := by
      have : (m : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨hmn, ?_⟩
    have hsub_eq : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub hmn.le).symm
    rw [hsub_eq] at hmul_lt
    have hsq_lt : (f n : ℝ) ^ 2 < (((n - m : ℕ) : ℝ) * R) ^ 2 := by
      have hfn_nn : (0 : ℝ) ≤ (f n : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [mul_pow, hR_sq] at hsq_lt
    exact_mod_cast hsq_lt
  · rintro ⟨hmn, hsq_nat⟩
    have hsq_R : (f n : ℝ) ^ 2 < ((n - m : ℕ) : ℝ) ^ 2 * R ^ 2 := by
      rw [hR_sq]; exact_mod_cast hsq_nat
    have hprod_pos : 0 ≤ ((n - m : ℕ) : ℝ) * R := by positivity
    have hmul_lt : (f n : ℝ) < ((n - m : ℕ) : ℝ) * R := by
      rw [← mul_pow] at hsq_R
      nlinarith
    rw [Nat.cast_sub hmn.le] at hmul_lt
    have hdiv_lt : (f n : ℝ) / R < (n : ℝ) - (m : ℝ) := (div_lt_iff₀ hR_pos).mpr hmul_lt
    linarith

private lemma zimand_card_low_lt {f h : ℕ → ℕ} (hge : ∀ n, n ≤ f n) {n : ℕ} (hn2 : 2 ≤ n) :
    let θ : ℝ := (n : ℝ) - (f n : ℝ) / (2 : ℝ) ^ ((h n : ℝ) / 2)
    let ψ : ℝ := (n : ℝ) - ((f n - n : ℕ) : ℝ) / ((2 ^ h n : ℕ) : ℝ)
    let U_n : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun v : Fin (2 ^ n) ↦ (plainComplexity (padBits n v.1) : ℝ) < θ
    (#U_n : ℝ) < (2 : ℝ) ^ ψ := by
  intro θ ψ U_n
  have hinj_pad : Set.InjOn (fun v : Fin (2 ^ n) ↦ padBits n v.1) (U_n : Set (Fin (2 ^ n))) :=
    fun v₁ _ v₂ _ hv ↦ Fin.ext <| by
      have := congrArg ofBits hv
      rwa [ofBits_padBits_of_lt v₁.2, ofBits_padBits_of_lt v₂.2] at this
  by_cases hθ1 : θ ≤ 1
  · have hempty : U_n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have hlt := (Finset.mem_filter.mp hv).2
      have hge1 : (1 : ℝ) ≤ (plainComplexity (padBits n v.1) : ℝ) := by
        exact_mod_cast plainComplexity_pos _
      linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_pos_of_pos (by norm_num) ψ
  push Not at hθ1
  set R : ℝ := (2 : ℝ) ^ ((h n : ℝ) / 2)
  set X : ℝ := (f n : ℝ) / R
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hR_sq : R * R = ((2 ^ h n : ℕ) : ℝ) := by
    dsimp [R]
    rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast,
      Nat.cast_pow, Nat.cast_ofNat]
  have hfn_ge_n : (n : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hge n
  have hn_ge2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  rcases hhn : h n with _ | _ | k_h
  · exfalso
    have hR1 : R = 1 := by simp [R, hhn]
    have hX_ge : (n : ℝ) ≤ X := by simpa [X, hR1] using hfn_ge_n
    dsimp [θ, X, R] at hθ1; rw [hhn] at hθ1; simp at hθ1; linarith
  · have hR_sq2 : R * R = 2 := by simpa [hhn] using hR_sq
    have hr_gt1 : 1 < R := by nlinarith
    have hr_lt32 : R < 3 / 2 := by nlinarith
    rcases eq_or_lt_of_le hn2 with rfl | hn3
    · exfalso
      have hf2 : (2 : ℝ) ≤ (f 2 : ℝ) := hfn_ge_n
      have hR_lt2 : R < 2 := by linarith
      have hX_gt1 : 1 < X := by
        dsimp [X]; rw [one_lt_div hR_pos]; linarith
      change 1 < (2 : ℝ) - X at hθ1; linarith
    · have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hX_lt : X < (n : ℝ) - 1 := by change 1 < (n : ℝ) - X at hθ1; linarith
      have hfn_lt : (f n : ℝ) < (3 / 2 : ℝ) * (n : ℝ) := by
        have h1 : (f n : ℝ) = X * R := by dsimp [X]; exact (div_mul_cancel₀ _ hR_pos.ne').symm
        nlinarith
      have hX_ge : (2 / 3 : ℝ) * (n : ℝ) ≤ X := by
        dsimp [X]; rw [le_div_iff₀ hR_pos]; nlinarith
      have hψ_gt : (3 / 4 : ℝ) * (n : ℝ) < ψ := by
        dsimp [ψ]
        rw [hhn, Nat.cast_sub (hge n), show ((2 ^ 1 : ℕ) : ℝ) = 2 by norm_num]
        linarith
      have hθ_le : θ + 1 ≤ ψ := by change (n : ℝ) - X + 1 ≤ ψ; linarith
      let A_n : Finset (List Bool) := U_n.image (fun v : Fin (2 ^ n) ↦ padBits n v.1)
      rw [← Finset.card_image_of_injOn hinj_pad]
      have hlt_A : (#A_n : ℝ) < (2 : ℝ) ^ (θ + 1) :=
        fact_measureC_lt_real fun σ hσ ↦ by
          rcases Finset.mem_image.mp hσ with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2
      exact hlt_A.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ_le)
  · have hh_ge2 : 2 ≤ h n := by omega
    have hR_ge2 : 2 ≤ R := by
      dsimp [R]
      have hexp : (1 : ℝ) ≤ (h n : ℝ) / 2 := by
        have : (2 : ℝ) ≤ (h n : ℝ) := by exact_mod_cast hh_ge2
        linarith
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have hloss_le : ((f n - n : ℕ) : ℝ) / ((2 ^ h n : ℕ) : ℝ) ≤ X / R := by
      rw [← hR_sq]
      have hsub_le : ((f n - n : ℕ) : ℝ) ≤ (f n : ℝ) := by exact_mod_cast Nat.sub_le (f n) n
      have h1 : ((f n - n : ℕ) : ℝ) / (R * R) ≤ (f n : ℝ) / (R * R) :=
        div_le_div_of_nonneg_right hsub_le (by positivity)
      simpa [X, div_div] using h1
    by_cases hX2 : 2 ≤ X
    · have hXR_le : X / R ≤ X - 1 := by
        have h1 : X / R ≤ X / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hR_ge2
        linarith
      have hθ_le : θ + 1 ≤ ψ := by
        dsimp [ψ]; change (n : ℝ) - X + 1 ≤ _; linarith
      let A_n : Finset (List Bool) := U_n.image (fun v : Fin (2 ^ n) ↦ padBits n v.1)
      rw [← Finset.card_image_of_injOn hinj_pad]
      have hlt_A : (#A_n : ℝ) < (2 : ℝ) ^ (θ + 1) :=
        fact_measureC_lt_real fun σ hσ ↦ by
          rcases Finset.mem_image.mp hσ with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2
      exact hlt_A.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ_le)
    · push Not at hX2
      have hX_pos : 0 < X := div_pos (by linarith) hR_pos
      have hXR_lt1 : X / R < 1 := (div_lt_one hR_pos).mpr (by linarith)
      have hψ_gt : (n : ℝ) - 1 < ψ := by dsimp [ψ]; linarith
      let A_n : Finset (List Bool) := U_n.image (fun v : Fin (2 ^ n) ↦ padBits n v.1)
      rw [← Finset.card_image_of_injOn hinj_pad]
      have hcard_le : #A_n ≤ 2 ^ (n - 1) := by
        refine card_length_eq_plainComplexity_lt_le (by omega) fun σ hσ ↦ ?_
        rcases Finset.mem_image.mp hσ with ⟨v, hv, rfl⟩
        refine ⟨length_padBits n v.1, ?_⟩
        have hlt_θ : (plainComplexity (padBits n v.1) : ℝ) < (n : ℝ) - X :=
          (Finset.mem_filter.mp hv).2
        have hlt_n : (plainComplexity (padBits n v.1) : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast hlt_n
      have hpow_eq : ((2 ^ (n - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) - 1) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub (by omega),
          Nat.cast_one]
      exact (show (#A_n : ℝ) ≤ ((2 ^ (n - 1) : ℕ) : ℝ) by exact_mod_cast hcard_le).trans_lt
        (hpow_eq ▸ Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hψ_gt)

private lemma zimand_rePred_single {f h : ℕ → ℕ} {E : List Bool → List Bool → List Bool}
    (hf : Computable f) (hh : Computable h) (hE_comp : Computable₂ E) :
    REPred (fun p : (ℕ × List Bool) × ℕ ↦
      (plainComplexity (E p.1.2 (padBits (h p.1.1) p.2)) : ℝ) <
        (p.1.1 : ℝ) - (f p.1.1 : ℝ) / (2 : ℝ) ^ ((h p.1.1 : ℝ) / 2)) := by
  classical
  have hlow_iff : ∀ (n : ℕ) (y : List Bool),
      (plainComplexity y : ℝ) < (n : ℝ) - (f n : ℝ) / (2 : ℝ) ^ ((h n : ℝ) / 2) ↔
        ∃ q : List Bool, y ∈ univPlainMachine q [] ∧
          q.length < n ∧ f n ^ 2 < (n - q.length) ^ 2 * 2 ^ h n := fun n y ↦ by
    refine ⟨fun hlt ↦ ?_, fun ⟨q, hqmem, hq_lt, hq_sq⟩ ↦ ?_⟩
    · obtain ⟨q, hqlen, hqmem⟩ := exists_prog_plainComplexity y
      obtain ⟨hmn, hsq⟩ := (zimand_low_nat_iff f h n (plainComplexity y)).mp hlt
      exact ⟨q, hqmem, hqlen ▸ hmn, hqlen ▸ hsq⟩
    · have hle : plainComplexity y ≤ q.length := plainComplexity_le hqmem
      have hsub_le : (n - q.length) ^ 2 ≤ (n - plainComplexity y) ^ 2 :=
        Nat.pow_le_pow_left (Nat.sub_le_sub_left hle n) 2
      exact (zimand_low_nat_iff f h n (plainComplexity y)).mpr
        ⟨hle.trans_lt hq_lt, hq_sq.trans_le (Nat.mul_le_mul_right (2 ^ h n) hsub_le)⟩
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hq_pred : REPred (fun s : ((ℕ × List Bool) × ℕ) × List Bool ↦
      E s.1.1.2 (padBits (h s.1.1.1) s.1.2) ∈ univPlainMachine s.2 [] ∧
        s.2.length < s.1.1.1 ∧
          f s.1.1.1 ^ 2 < (s.1.1.1 - s.2.length) ^ 2 * 2 ^ h s.1.1.1) := by
    have hy : Computable (fun s : ((ℕ × List Bool) × ℕ) × List Bool ↦
        E s.1.1.2 (padBits (h s.1.1.1) s.1.2)) :=
      hE_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
        (primrec_padBits.to_comp.comp
          (hh.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          (Computable.snd.comp Computable.fst))
    have hn_s : Computable (fun s : ((ℕ × List Bool) × ℕ) × List Bool ↦ s.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hq_s : Computable (fun s : ((ℕ × List Bool) × ℕ) × List Bool ↦ s.2) := Computable.snd
    have hqlen_s := Primrec.list_length.to_comp.comp hq_s
    have hfn_s := hf.comp hn_s
    have h2hn_s := primrec_pow.to_comp.comp (Computable.const 2) (hh.comp hn_s)
    have hfn_sq := Primrec.nat_mul.to_comp.comp hfn_s hfn_s
    have hdiff_s := Primrec.nat_sub.to_comp.comp hn_s hqlen_s
    have hrhs_s := Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp hdiff_s hdiff_s) h2hn_s
    have hcond_s : Computable (fun s : ((ℕ × List Bool) × ℕ) × List Bool ↦
        decide (s.2.length < s.1.1.1 ∧
          f s.1.1.1 ^ 2 < (s.1.1.1 - s.2.length) ^ 2 * 2 ^ h s.1.1.1)) :=
      (Primrec.and.to_comp.comp
        (Primrec.nat_lt.decide.to_comp.comp hqlen_s hn_s)
        (Primrec.nat_lt.decide.to_comp.comp hfn_sq hrhs_s)).of_eq fun s ↦ by
          simp [sq]
    have hboth : Computable (fun p : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool ↦
        decide (p.2 = E p.1.1.1.2 (padBits (h p.1.1.1.1) p.1.1.2)) &&
          decide (p.1.2.length < p.1.1.1.1 ∧
            f p.1.1.1.1 ^ 2 < (p.1.1.1.1 - p.1.2.length) ^ 2 * 2 ^ h p.1.1.1.1)) :=
      Primrec.and.to_comp.comp
        ((Primrec.eq (α := List Bool)).decide.to_comp.comp Computable.snd (hy.comp Computable.fst))
        (hcond_s.comp Computable.fst)
    have hcheck : Partrec (fun s : ((ℕ × List Bool) × ℕ) × List Bool ↦
        (univPlainMachine s.2 []).bind fun out ↦
          bif decide (out = E s.1.1.2 (padBits (h s.1.1.1) s.1.2)) &&
              decide (s.2.length < s.1.1.1 ∧
                f s.1.1.1 ^ 2 < (s.1.1.1 - s.2.length) ^ 2 * 2 ^ h s.1.1.1)
          then Part.some () else Part.none) :=
      (Partrec₂.comp hU hq_s (Computable.const [])).bind
        (Partrec.cond hboth (Computable.const ()).partrec (Partrec.const' Part.none))
    refine hcheck.dom_re.of_eq fun s ↦ ?_
    rw [Part.bind_dom]
    refine ⟨fun ⟨hdom, hcond⟩ ↦ ?_, fun ⟨hmem, hlt1, hlt2⟩ ↦ ?_⟩
    · by_cases heq :
          (univPlainMachine s.2 []).get hdom = E s.1.1.2 (padBits (h s.1.1.1) s.1.2) <;>
        by_cases hlt : s.2.length < s.1.1.1 ∧
          f s.1.1.1 ^ 2 < (s.1.1.1 - s.2.length) ^ 2 * 2 ^ h s.1.1.1
      · exact ⟨heq ▸ Part.get_mem hdom, hlt.1, hlt.2⟩
      all_goals simp [heq, hlt] at hcond
    · have hdom : (univPlainMachine s.2 []).Dom := Part.dom_iff_mem.mpr ⟨_, hmem⟩
      exact ⟨hdom, by simp [Part.mem_unique (Part.get_mem hdom) hmem, hlt1, hlt2]⟩
  obtain ⟨step1, hstep1, hspec1⟩ := rePred_iff_exists_primrec₂_bool.mp hq_pred
  exact rePred_iff_exists_primrec₂_bool.mpr
    ⟨fun a t ↦ step1 (a, (Encodable.decode₂ (List Bool) t.unpair.1).getD []) t.unpair.2,
      hstep1.comp (Primrec.fst.pair (Primrec.option_getD.comp
        (Primrec.decode₂.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
        (Primrec.const []))) (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)),
      fun a ↦ by
        rw [hlow_iff]
        exact ⟨fun ⟨q, hq1, hq2, hq3⟩ ↦ let ⟨t₀, ht₀⟩ := (hspec1 (a, q)).mp ⟨hq1, hq2, hq3⟩
          ⟨Nat.pair (Encodable.encode q) t₀,
            by simpa [Nat.unpair_pair, Encodable.decode₂_encode] using ht₀⟩,
          fun ⟨t, ht⟩ ↦ ⟨_, (hspec1 _).mpr ⟨t.unpair.2, ht⟩⟩⟩⟩

private lemma zimand_rePred_all_advice {f h : ℕ → ℕ} (hf : Computable f) (hh : Computable h)
    {P : (ℕ × List Bool) × ℕ → Prop} (hP : REPred P) :
    REPred (fun p : ℕ × List Bool ↦
      2 ≤ p.1 ∧ p.2.length = f p.1 ∧ ∀ j : Fin (2 ^ h p.1), P (p, j.1)) := by
  classical
  obtain ⟨stepV, hstepV, hspecV⟩ := rePred_iff_exists_primrec₂_bool.mp hP
  have hex_step : Primrec₂ (fun (pj : (ℕ × List Bool) × ℕ) (B : ℕ) ↦
      decide (0 < ((List.range (B + 1)).filter (stepV pj)).length)) :=
    (Primrec.nat_lt.comp (Primrec.const (0 : ℕ))
      (primrec_countLt (Primrec.succ.comp Primrec.snd)
        (hstepV.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).decide.to₂
  let allJ : (ℕ × List Bool) → ℕ → Bool := fun p B ↦
    decide (2 ≤ p.1) && (decide (p.2.length = f p.1) &&
      decide ((((List.range (2 ^ h p.1)).filter fun j ↦
        decide (0 < ((List.range (B + 1)).filter (stepV (p, j))).length)).length) = 2 ^ h p.1))
  have hall_j : Computable₂ allJ := by
    have hp_fst : Computable (fun x : (ℕ × List Bool) × ℕ ↦ x.1) := Computable.fst
    have hn_ge2 : Computable (fun x : (ℕ × List Bool) × ℕ ↦ decide (2 ≤ x.1.1)) :=
      (Primrec.nat_le.comp (Primrec.const 2)
        (Primrec.fst.comp Primrec.fst)).decide.to_comp
    have hlen_eq : Computable (fun x : (ℕ × List Bool) × ℕ ↦ decide (x.1.2.length = f x.1.1)) :=
      (Primrec.eq (α := ℕ)).decide.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp hp_fst))
        (hf.comp (Computable.fst.comp hp_fst))
    have hcnt_j : Primrec (fun q : (ℕ × (ℕ × List Bool)) × ℕ ↦
        ((List.range (2 ^ q.1.1)).filter fun j ↦
          decide (0 < ((List.range (q.2 + 1)).filter (stepV (q.1.2, j))).length)).length) :=
      primrec_countLt (primrec_pow.comp (Primrec.const (2 : ℕ)) (Primrec.fst.comp Primrec.fst))
        (hex_step.comp ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
          (Primrec.snd.comp Primrec.fst)).to₂
    have hcomp_cnt := hcnt_j.to_comp.comp
      (((hh.comp (Computable.fst.comp hp_fst)).pair hp_fst).pair Computable.snd)
    have h2h := primrec_pow.to_comp.comp (Computable.const 2)
      (hh.comp (Computable.fst.comp hp_fst))
    exact (Primrec.and.to_comp.comp hn_ge2
      (Primrec.and.to_comp.comp hlen_eq
        ((Primrec.eq (α := ℕ)).decide.to_comp.comp hcomp_cnt h2h))).to₂
  refine ((Partrec.rfind hall_j.partrec₂).dom_re.of_eq fun p ↦ ?_)
  rw [Nat.rfind_dom]
  refine ⟨fun ⟨B, hB, _⟩ ↦ ?_, fun ⟨hn2, hlen, hall⟩ ↦ ?_⟩
  · have hB' : allJ p B = true := (Part.mem_some_iff.mp (hB : true ∈ Part.some (allJ p B))).symm
    dsimp only [allJ] at hB'
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      decide_eq_true_iff, filter_range_length_eq_iff] at hB'
    refine ⟨hB'.1, hB'.2.1, fun j ↦ ?_⟩
    have hpos := hB'.2.2 j.1 j.2
    rw [decide_eq_true_iff, filter_range_length_eq_card, Finset.card_pos] at hpos
    obtain ⟨t, ht⟩ := hpos
    exact (hspecV (p, j.1)).mpr ⟨t, (Finset.mem_filter.mp ht).2⟩
  · choose ts hts using fun j : Fin (2 ^ h p.1) ↦ (hspecV (p, j.1)).mp (hall j)
    refine ⟨Finset.univ.sup ts, ?_, fun _ ↦ trivial⟩
    change true ∈ Part.some (allJ p (Finset.univ.sup ts))
    rw [Part.mem_some_iff]; symm; dsimp only [allJ]
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      decide_eq_true_iff, filter_range_length_eq_iff]
    refine ⟨hn2, hlen, fun j hj ↦ ?_⟩
    rw [decide_eq_true_iff, filter_range_length_eq_card, Finset.card_pos]
    let jf : Fin (2 ^ h p.1) := ⟨j, hj⟩
    exact ⟨ts jf, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ jf))), hts jf⟩⟩

/-- Unbounded-advice Kolmogorov extraction with Zimand's exact `2 ^ (h n / 2)` bound: for any
computable `f, h : ℕ → ℕ` with `∀ n, n ≤ f n` and `n ↦ (f n, h n)` injective, there exist a total
computable `E` and `d : ℕ` such that whenever `|x| = f n`, every advice `a` of length `h n` yields
`|E x a| = n`, and if `n + d ≤ C(x)` then some `a` of length `h n` satisfies
`n - f n / 2 ^ (h n / 2) ≤ C(E x a)`. -/
theorem thm_zimand_unbounded_advice {f h : ℕ → ℕ}
    (hf : Computable f) (hh : Computable h) (hge : ∀ n, n ≤ f n)
    (hinj : Function.Injective (fun n ↦ (f n, h n))) :
    ∃ (E : List Bool → List Bool → List Bool) (d : ℕ),
      Computable₂ E ∧
      ∀ (n : ℕ) (x : List Bool), x.length = f n →
        (∀ a : List Bool, a.length = h n → (E x a).length = n) ∧
        ((n : ℝ) + (d : ℝ) ≤ (plainComplexity x : ℝ) →
          ∃ a : List Bool, a.length = h n ∧
            (n : ℝ) - (f n : ℝ) / (2 : ℝ) ^ ((h n : ℝ) / 2) ≤
              (plainComplexity (E x a) : ℝ)) := by
  classical
  obtain ⟨coord, hcoord_comp, hcoord_lt, hcoord_good⟩ :=
    exists_computable_good_tupleGraph hf hh hge
  let matchPred : (ℕ × ℕ) → ℕ → Bool := fun p m ↦ decide ((f m = p.1 ∧ h m = p.2) ∨ p.1 < m)
  have hmatch_comp : Computable₂ matchPred := by
    have hp : Computable (fun q : (ℕ × ℕ) × ℕ ↦ q.1) := Computable.fst
    have hm : Computable (fun q : (ℕ × ℕ) × ℕ ↦ q.2) := Computable.snd
    have hp1 : Computable (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := Computable.fst.comp hp
    have hp2 : Computable (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := Computable.snd.comp hp
    have h1 := Primrec.eq.decide.to_comp.comp (hf.comp hm) hp1
    have h2 := Primrec.eq.decide.to_comp.comp (hh.comp hm) hp2
    have h3 := Primrec.nat_lt.decide.to_comp.comp hp1 hm
    have hraw := Primrec.or.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3
    have hraw' : Computable (fun q : (ℕ × ℕ) × ℕ ↦ matchPred q.1 q.2) :=
      hraw.of_eq fun ⟨p, m⟩ ↦ by
        dsimp [matchPred]
        by_cases a : f m = p.1 <;> by_cases b : h m = p.2 <;> by_cases c : p.1 < m <;>
          simp [a, b, c]
    exact hraw'.to₂
  have hex_match : ∀ p : ℕ × ℕ, ∃ m : ℕ, matchPred p m = true :=
    fun p ↦ ⟨p.1 + 1, by simp [matchPred]⟩
  let recoverN : (ℕ × ℕ) → ℕ := fun p ↦ Nat.find (hex_match p)
  have hrec_comp : Computable recoverN := computable_find hmatch_comp hex_match
  have hrec_eq : ∀ n : ℕ, recoverN (f n, h n) = n := fun n ↦ by
    refine (Nat.find_eq_iff (hex_match (f n, h n))).mpr ⟨by simp [matchPred], fun m hm ↦ ?_⟩
    simp only [matchPred, decide_eq_true_iff, not_or, not_and, not_lt]
    exact ⟨fun hfm hhm ↦ absurd (hinj (Prod.ext hfm hhm)) hm.ne, hm.le.trans (hge n)⟩
  let E : List Bool → List Bool → List Bool := fun x a ↦
    let n := recoverN (x.length, a.length)
    padBits n (coord n (ofBits x % 2 ^ f n) (ofBits a % 2 ^ h n))
  have hE_comp : Computable₂ E := by
    have hx : Computable (fun q : List Bool × List Bool ↦ q.1) := Computable.fst
    have ha : Computable (fun q : List Bool × List Bool ↦ q.2) := Computable.snd
    have hn_p := hrec_comp.comp ((Primrec.list_length.to_comp.comp hx).pair
      (Primrec.list_length.to_comp.comp ha))
    have he_p := Primrec.nat_mod.to_comp.comp (primrec_ofBits.to_comp.comp hx)
      (primrec_pow.to_comp.comp (Computable.const 2) (hf.comp hn_p))
    have hj_p := Primrec.nat_mod.to_comp.comp (primrec_ofBits.to_comp.comp ha)
      (primrec_pow.to_comp.comp (Computable.const 2) (hh.comp hn_p))
    exact (primrec_padBits.to_comp.comp hn_p (hcoord_comp.comp ((hn_p.pair he_p).pair hj_p))).to₂
  let θ : ℕ → ℝ := fun n ↦ (n : ℝ) - (f n : ℝ) / (2 : ℝ) ^ ((h n : ℝ) / 2)
  let V : ℕ → Set (List Bool) := fun n ↦
    {x : List Bool | 2 ≤ n ∧ x.length = f n ∧
      ∀ j : Fin (2 ^ h n), (plainComplexity (E x (padBits (h n) j.1)) : ℝ) < θ n}
  have hRE_V : REPred (fun p : ℕ × List Bool ↦ p.2 ∈ V p.1) :=
    zimand_rePred_all_advice hf hh (zimand_rePred_single hf hh hE_comp)
  have hfin_card_V : ∀ n : ℕ, (V n).Finite ∧ Nat.card (V n) ≤ 2 ^ (n + 6) := fun n ↦ by
    by_cases hn2 : 2 ≤ n
    · let G_n : Fin (2 ^ f n) → Fin (2 ^ h n) → Fin (2 ^ n) :=
        fun e j ↦ ⟨coord n e.1 j.1, hcoord_lt n e.1 j.1⟩
      let U_n : Finset (Fin (2 ^ n)) :=
        Finset.univ.filter fun v : Fin (2 ^ n) ↦ (plainComplexity (padBits n v.1) : ℝ) < θ n
      have hUn_lt := zimand_card_low_lt (h := h) hge hn2
      have hedge_le : tupleEdgeCount G_n U_n ≤ 2 ^ (n + 6) :=
        hcoord_good n U_n ((nat_lt_iff_rpow_advice_threshold n (f n) (h n) #U_n).mpr hUn_lt)
      rw [tupleEdgeCount_def] at hedge_le
      let S_good : Finset (Fin (2 ^ f n)) :=
        Finset.univ.filter fun e : Fin (2 ^ f n) ↦ ∀ j : Fin (2 ^ h n), G_n e j ∈ U_n
      let toEdge : V n → {e : Fin (2 ^ f n) // e ∈ S_good} := fun x ↦
        ⟨⟨ofBits x.1, x.2.2.1 ▸ ofBits_lt_two_pow_length x.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hxE : E x.1 (padBits (h n) j.1) = padBits n (coord n (ofBits x.1) j.1) := by
                dsimp only [E]
                rw [x.2.2.1, length_padBits, hrec_eq n,
                  Nat.mod_eq_of_lt (x.2.2.1 ▸ ofBits_lt_two_pow_length x.1),
                  ofBits_padBits_of_lt j.2, Nat.mod_eq_of_lt j.2]
              have hlt_x := x.2.2.2 j; rwa [hxE] at hlt_x⟩⟩⟩
      have htoEdge_inj : Function.Injective toEdge := fun x₁ x₂ hx ↦ Subtype.ext <| by
        have hof : ofBits x₁.1 = ofBits x₂.1 := congrArg (fun q ↦ q.1.1) hx
        rw [← padBits_length_ofBits x₁.1, ← padBits_length_ofBits x₂.1,
          x₁.2.2.1, x₂.2.2.1, hof]
      have : Finite (V n) := Finite.of_injective toEdge htoEdge_inj
      have hcardV : Nat.card (V n) ≤ #S_good := by
        simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using
          Nat.card_le_card_of_injective toEdge htoEdge_inj
      exact ⟨Set.toFinite (V n), hcardV.trans hedge_le⟩
    · have hempty : V n = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hn2 hx.1
      rw [hempty]
      exact ⟨Set.finite_empty, by simp⟩
  obtain ⟨c₁, hc₁⟩ := (prop_small_ce_sets hRE_V (k := fun n ↦ n + 6)
    (fun n _ ↦ (hfin_card_V n).1) (fun n _ ↦ (hfin_card_V n).2)).1
  obtain ⟨c₂, hc₂⟩ := plainComplexityNatCond_add_six_le
  let d : ℕ := 6 + 2 * c₂ + c₁ + 1
  refine ⟨E, d, hE_comp, fun n x hxlen ↦ ⟨fun a halen ↦ ?_, fun hCx ↦ ?_⟩⟩
  · dsimp only [E]; rw [hxlen, halen, hrec_eq n, length_padBits]
  · rcases n with _ | _ | n'
    · refine ⟨padBits (h 0) 0, length_padBits (h 0) 0, ?_⟩
      have hdiv_nn : 0 ≤ (f 0 : ℝ) / (2 : ℝ) ^ ((h 0 : ℝ) / 2) := by positivity
      have hC_nn : (0 : ℝ) ≤ (plainComplexity (E x (padBits (h 0) 0)) : ℝ) := by positivity
      simp only [Nat.cast_zero]; linarith
    · refine ⟨padBits (h 1) 0, length_padBits (h 1) 0, ?_⟩
      have hdiv_nn : 0 ≤ (f 1 : ℝ) / (2 : ℝ) ^ ((h 1 : ℝ) / 2) := by positivity
      have hC_ge1 : (1 : ℝ) ≤ (plainComplexity (E x (padBits (h 1) 0)) : ℝ) := by
        exact_mod_cast plainComplexity_pos _
      have h1_cast : ((Nat.succ 0 : ℕ) : ℝ) = 1 := by norm_num
      linarith
    · set m := n' + 2
      have hm2 : 2 ≤ m := by omega
      have hx_notMem : x ∉ V m := fun hxV ↦ by
        have hlt : plainComplexity x < m + d := by
          have := hc₁ m (by omega) x hxV; have := hc₂ m; dsimp [d]; omega
        linarith [show (plainComplexity x : ℝ) < (m : ℝ) + (d : ℝ) by exact_mod_cast hlt]
      have hnot_all : ¬ ∀ j : Fin (2 ^ h m),
          (plainComplexity (E x (padBits (h m) j.1)) : ℝ) < θ m :=
        fun hall ↦ hx_notMem ⟨hm2, hxlen, hall⟩
      push Not at hnot_all
      obtain ⟨j, hj⟩ := hnot_all
      exact ⟨padBits (h m) j.1, length_padBits (h m) j.1, hj⟩

end ZimandTheorem

section ZimandAsymptotics

private lemma advice_loss_le_zimand_aux (f h : ℕ → ℕ) (n : ℕ) :
    ((f n - n : ℕ) : ℝ) / ((2 ^ h n : ℕ) : ℝ) ≤ (f n : ℝ) / (2 : ℝ) ^ ((h n : ℝ) / 2) := by
  have hnum : ((f n - n : ℕ) : ℝ) ≤ (f n : ℝ) := by exact_mod_cast Nat.sub_le (f n) n
  have hden : (2 : ℝ) ^ ((h n : ℝ) / 2) ≤ ((2 ^ h n : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (h n)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by have : (0 : ℝ) ≤ (h n : ℝ) := Nat.cast_nonneg (h n); linarith)
  exact (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (by norm_num) _) hden)

/-- Sublinear advice-loss bound under `log (f n / n) = o(h n)` alone (without requiring `h n → ∞`):
`((f n - n) / 2 ^ (h n) + d) = o(n)`. -/
theorem advice_sub_loss_isLittleO {f h : ℕ → ℕ} (hge : ∀ n, n ≤ f n)
    (hlog : (fun n : ℕ ↦ Real.log ((f n : ℝ) / (n : ℝ))) =o[atTop] (fun n : ℕ ↦ (h n : ℝ)))
    (d : ℕ) :
    (fun n : ℕ ↦ ((f n - n : ℕ) : ℝ) / ((2 ^ h n : ℕ) : ℝ) + (d : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub_o : (fun n : ℕ ↦ ((f n - n : ℕ) : ℝ) / ((2 ^ h n : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
    rw [isLittleO_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((4 / Real.log 2) * |Real.log ε| + 1)
    have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK.le
    have hlog1ε : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    let δ : ℝ := min ((1 / 4) * Real.log 2) (Real.log (1 + ε) / (K : ℝ))
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hlog1ε hK_pos)
    filter_upwards [hlog.bound hδ_pos, eventually_ge_atTop 1] with n hn_log hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hdiv_ge1 : 1 ≤ (f n : ℝ) / (n : ℝ) :=
      (one_le_div hn_pos).mpr (by exact_mod_cast hge n)
    rw [Real.norm_of_nonneg (Real.log_nonneg hdiv_ge1),
      Real.norm_of_nonneg (Nat.cast_nonneg (h n))] at hn_log
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hn_pos.le]
    by_cases hhK : K ≤ h n
    · have hn_log1 : Real.log ((f n : ℝ) / (n : ℝ)) ≤ (1 / 4) * Real.log 2 * (h n : ℝ) :=
        hn_log.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
      have hratio_le : (f n : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ ((h n : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.exp_log (lt_of_lt_of_le zero_lt_one hdiv_ge1)]
        exact Real.exp_le_exp.mpr (by linarith)
      have hquarter_le : (2 : ℝ) ^ (-(h n : ℝ) / 4) ≤ ε := by
        have hn_h_r : (K : ℝ) ≤ (h n : ℝ) := by exact_mod_cast hhK
        have hh_gt : (4 / Real.log 2) * |Real.log ε| < (h n : ℝ) := by linarith
        have hmul := mul_lt_mul_of_pos_left hh_gt hlog2_pos
        have hlhs_eq : Real.log 2 * (4 / Real.log 2 * |Real.log ε|) = 4 * |Real.log ε| := by
          field_simp [hlog2_pos.ne']
        rw [hlhs_eq] at hmul
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hε]
        exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (Real.log ε)])
      have hzim_le : (f n : ℝ) / (2 : ℝ) ^ ((h n : ℝ) / 2) ≤ ε * (n : ℝ) := by
        have hrewrite : (f n : ℝ) / (2 : ℝ) ^ ((h n : ℝ) / 2) =
            ((f n : ℝ) / (n : ℝ)) * (2 : ℝ) ^ (-(h n : ℝ) / 2) * (n : ℝ) := by
          rw [show -(h n : ℝ) / 2 = -((h n : ℝ) / 2) by ring, Real.rpow_neg (by norm_num)]
          field_simp [hn_pos.ne']
        rw [hrewrite]
        have hprod : ((f n : ℝ) / (n : ℝ)) * (2 : ℝ) ^ (-(h n : ℝ) / 2) ≤ ε :=
          calc ((f n : ℝ) / (n : ℝ)) * (2 : ℝ) ^ (-(h n : ℝ) / 2)
              ≤ (2 : ℝ) ^ ((h n : ℝ) / 4) * (2 : ℝ) ^ (-(h n : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hratio_le (by positivity)
            _ = (2 : ℝ) ^ (-(h n : ℝ) / 4) := by
                rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            _ ≤ ε := hquarter_le
        exact mul_le_mul_of_nonneg_right hprod hn_pos.le
      exact (advice_loss_le_zimand_aux f h n).trans hzim_le
    · push Not at hhK
      have hh_le_K : (h n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hhK.le
      have hn_log2 : Real.log ((f n : ℝ) / (n : ℝ)) ≤ Real.log (1 + ε) := by
        calc Real.log ((f n : ℝ) / (n : ℝ))
            ≤ (Real.log (1 + ε) / (K : ℝ)) * (h n : ℝ) :=
              hn_log.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
          _ ≤ (Real.log (1 + ε) / (K : ℝ)) * (K : ℝ) :=
              mul_le_mul_of_nonneg_left hh_le_K (div_pos hlog1ε hK_pos).le
          _ = Real.log (1 + ε) := div_mul_cancel₀ _ hK_pos.ne'
      have hdiv_le : (f n : ℝ) / (n : ℝ) ≤ 1 + ε := by
        rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one hdiv_ge1),
          ← Real.exp_log (by linarith : 0 < 1 + ε)]
        exact Real.exp_le_exp.mpr hn_log2
      have hsub_le : ((f n - n : ℕ) : ℝ) ≤ ε * (n : ℝ) := by
        rw [Nat.cast_sub (hge n)]
        have := (div_le_iff₀ hn_pos).mp hdiv_le
        linarith
      have hpow_ge1 : (1 : ℝ) ≤ ((2 ^ h n : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow (h n) 2 (by norm_num)
      exact (div_le_self (Nat.cast_nonneg _) hpow_ge1).trans hsub_le
  have hd_o : (fun _ : ℕ ↦ (d : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    rw [isLittleO_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((d : ℝ) / ε)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg d), Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have hlt : (d : ℝ) / ε < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
    linarith [((div_lt_iff₀ hε).mp hlt).le]
  exact hsub_o.add hd_o

/-- Asymptotic `o(n)` bounds for both `(f n) / 2 ^ (h n / 2)` and `(f n - n) / 2 ^ (h n) + d`
when `n ≤ f n`, `log (f n / n) = o(h n)`, and `h n → ∞`. -/
theorem cor_unbounded_advice_littleO {f h : ℕ → ℕ} (hge : ∀ n, n ≤ f n)
    (hlog : (fun n : ℕ ↦ Real.log ((f n : ℝ) / (n : ℝ))) =o[atTop] (fun n : ℕ ↦ (h n : ℝ)))
    (hh_inf : Tendsto h atTop atTop) (d : ℕ) :
    (fun n : ℕ ↦ (f n : ℝ) / (2 : ℝ) ^ ((h n : ℝ) / 2)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      (fun n : ℕ ↦ ((f n - n : ℕ) : ℝ) / ((2 ^ h n : ℕ) : ℝ) + (d : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨?_, advice_sub_loss_isLittleO hge hlog d⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ((4 / Real.log 2) * |Real.log ε| + 1)
  filter_upwards [hlog.bound (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hlog2_pos),
    hh_inf.eventually_ge_atTop K, eventually_ge_atTop 1] with n hn_log hn_h hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hdiv_ge1 : 1 ≤ (f n : ℝ) / (n : ℝ) :=
    (one_le_div hn_pos).mpr (by exact_mod_cast hge n)
  rw [Real.norm_of_nonneg (Real.log_nonneg hdiv_ge1),
    Real.norm_of_nonneg (Nat.cast_nonneg (h n))] at hn_log
  have hratio_le : (f n : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ ((h n : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Real.exp_log (lt_of_lt_of_le zero_lt_one hdiv_ge1)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hquarter_le : (2 : ℝ) ^ (-(h n : ℝ) / 4) ≤ ε := by
    have hn_h_r : (K : ℝ) ≤ (h n : ℝ) := by exact_mod_cast hn_h
    have hh_gt : (4 / Real.log 2) * |Real.log ε| < (h n : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_left hh_gt hlog2_pos
    have hlhs_eq : Real.log 2 * (4 / Real.log 2 * |Real.log ε|) = 4 * |Real.log ε| := by
      field_simp [hlog2_pos.ne']
    rw [hlhs_eq] at hmul
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hε]
    exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (Real.log ε)])
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hn_pos.le]
  have hrewrite : (f n : ℝ) / (2 : ℝ) ^ ((h n : ℝ) / 2) =
      ((f n : ℝ) / (n : ℝ)) * (2 : ℝ) ^ (-(h n : ℝ) / 2) * (n : ℝ) := by
    rw [show -(h n : ℝ) / 2 = -((h n : ℝ) / 2) by ring, Real.rpow_neg (by norm_num)]
    field_simp [hn_pos.ne']
  rw [hrewrite]
  have hprod : ((f n : ℝ) / (n : ℝ)) * (2 : ℝ) ^ (-(h n : ℝ) / 2) ≤ ε :=
    calc ((f n : ℝ) / (n : ℝ)) * (2 : ℝ) ^ (-(h n : ℝ) / 2)
        ≤ (2 : ℝ) ^ ((h n : ℝ) / 4) * (2 : ℝ) ^ (-(h n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hratio_le (by positivity)
      _ = (2 : ℝ) ^ (-(h n : ℝ) / 4) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ ε := hquarter_le
  exact mul_le_mul_of_nonneg_right hprod hn_pos.le

/-- Asymptotic `n - o(n)` extraction consequence: for any computable `f, h : ℕ → ℕ` satisfying
`∀ n, n ≤ f n`, `Function.Injective (fun n ↦ (f n, h n))`, and `log (f n / n) = o(h n)`, there
exist a total computable `E`, `d : ℕ`, and `g : ℕ → ℝ` with `g =o[atTop] (fun n ↦ (n : ℝ))` such
that whenever `|x| = f n` and `n + d ≤ C(x)`, some advice `a` of length `h n` achieves
`n - g n ≤ C(E x a)` (and `|E x a| = n` for all `|a| = h n`). -/
theorem thm_zimand_unbounded_advice_littleO {f h : ℕ → ℕ}
    (hf : Computable f) (hh : Computable h) (hge : ∀ n, n ≤ f n)
    (hinj : Function.Injective (fun n ↦ (f n, h n)))
    (hlog : (fun n : ℕ ↦ Real.log ((f n : ℝ) / (n : ℝ))) =o[atTop] (fun n : ℕ ↦ (h n : ℝ))) :
    ∃ (E : List Bool → List Bool → List Bool) (d : ℕ) (g : ℕ → ℝ),
      Computable₂ E ∧
      g =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ (n : ℕ) (x : List Bool), x.length = f n →
        (∀ a : List Bool, a.length = h n → (E x a).length = n) ∧
        ((n : ℝ) + (d : ℝ) ≤ (plainComplexity x : ℝ) →
          ∃ a : List Bool, a.length = h n ∧
            (n : ℝ) - g n ≤ (plainComplexity (E x a) : ℝ)) := by
  obtain ⟨E, d, hE, hspec⟩ := thm_unbounded_advice hf hh hge hinj
  refine ⟨E, d, fun n ↦ ((f n - n : ℕ) : ℝ) / ((2 ^ h n : ℕ) : ℝ) + (d : ℝ), hE,
    advice_sub_loss_isLittleO hge hlog d, fun n x hxlen ↦ ⟨(hspec n x hxlen).1, fun hCx ↦ ?_⟩⟩
  obtain ⟨a, halen, haC⟩ := (hspec n x hxlen).2 hCx
  exact ⟨a, halen, by linarith⟩

/-- Counterexample showing `Tendsto h atTop atTop` is required for `f(n) / 2 ^ (h(n) / 2) = o(n)`:
at `f n = n` and `h n = 0`, `log (f n / n) = 0 = o(h n)`, yet `f n / 2 ^ (h n / 2) = n` is not
`o(n)`. -/
theorem erratum_zimand_littleO_bounded_h :
    Computable (fun n : ℕ ↦ n) ∧ Computable (fun _ : ℕ ↦ (0 : ℕ)) ∧
      (∀ n : ℕ, n ≤ n) ∧ Function.Injective (fun n : ℕ ↦ (n, (0 : ℕ))) ∧
      (fun n : ℕ ↦ Real.log ((n : ℝ) / (n : ℝ))) =o[atTop] (fun _ : ℕ ↦ ((0 : ℕ) : ℝ)) ∧
      ¬ ((fun n : ℕ ↦ (n : ℝ) / (2 : ℝ) ^ (((0 : ℕ) : ℝ) / 2)) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ))) := by
  refine ⟨Computable.id, Computable.const 0, fun _ ↦ le_rfl, fun _ _ hp ↦ congrArg Prod.fst hp,
    ?_, ?_⟩
  · rw [isLittleO_iff]
    intro _ _
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp [div_self hn0]
  · intro ho
    have hb := ho.bound (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hb
    have h1 := hN (max N 1) (le_max_left N 1)
    have hpos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, div_one,
      Real.norm_of_nonneg (Nat.cast_nonneg (max N 1))] at h1
    linarith

end ZimandAsymptotics

end Papers.arxiv_1806_05936

end
