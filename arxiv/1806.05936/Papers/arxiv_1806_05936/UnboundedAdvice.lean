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

public import Papers.arxiv_1806_05936.UnboundedAdviceGraph
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Computability.RE

import Papers.arxiv_1806_05936.KolmogorovPrelims
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.KolmogorovComplexity.Invariance
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import PaperLib.Computability.Primrec.NormalForm
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Unbounded-Advice Extractors, Threshold Asymptotics, and Boundary Counterexamples

This module formalizes Theorem 5.3 ("Going beyond constant-size advice") of `arXiv:1806.05936v2`,
together with the asymptotic threshold estimates for `h`-bit advice (`k = 2 ^ h`) and real-carrier
counterexamples certifying boundary-case repairs documented in `README.md` (`## Formalization
Notes`), while Theorem 5.2 and its asymptotic `n - o(n)` corollaries live in
`Papers.arxiv_1806_05936.ZimandAdvice`.

## Main declarations

- `Papers.arxiv_1806_05936.thresholdRatio_two_pow_sub`,
  `Papers.arxiv_1806_05936.thresholdRatio_two_pow_bounds`,
  `Papers.arxiv_1806_05936.thresholdRatio_two_pow_isLittleO`: exact identity, quadratic-error
  sandwich, and `o(2 ^ (-h))` expansion for Theorem 5.1 (`thm:vv-improved`).
- `Papers.arxiv_1806_05936.thresholdRatio_two_pow_le_vv`,
  `Papers.arxiv_1806_05936.thresholdRatio_two_pow_lt_vv`: comparison against the
  Vereshchagin–Vyugin / Zimand bound `1 - (1 - α) / (2 ^ (h + 1) - 1)` (Theorem 1.4, `thm:vv`).
- `Papers.arxiv_1806_05936.thm_unbounded_advice`,
  `Papers.arxiv_1806_05936.thm_unbounded_advice_of_injective`: Theorem 5.3 (unbounded computable
  advice extraction with loss `(f n - n) / 2 ^ (h n)`).
- `Papers.arxiv_1806_05936.erratum_thm_main_pos_small_n`,
  `Papers.arxiv_1806_05936.erratum_rem_lb_alpha_eq_one`,
  `Papers.arxiv_1806_05936.erratum_prop_sqrt_deviation_alpha_eq_zero`,
  `Papers.arxiv_1806_05936.erratum_lem_negative_partial_two_empty`,
  `Papers.arxiv_1806_05936.erratum_thm_unbounded_advice_non_injective`: real-carrier
  counterexamples for omitted boundary hypotheses in `arXiv:1806.05936v2`.

## Source correspondence

- `dimension_extractors_6.tex`, Theorem 1.4 (lines 116–118) and Section 5 (lines 1085–1138):
  Theorem 5.1 (lines 1089–1095) and Theorem 5.3 (lines 1108–1137).
- Adapted from `arXiv:1806.05936v2`.

## Formalization Notes

- Theorems 5.2 and 5.3 (lines 1099–1110) omit injectivity of `n ↦ (f n, h n)`; certified necessary
  even when `log (f n / n) = o(h n)` and `h n → ∞` by `injective_pair_of_advice_length` and
  `erratum_thm_unbounded_advice_non_injective`.
-/

public section

namespace Papers.arxiv_1806_05936

open Asymptotics Computability Filter
open scoped Finset

section ThresholdAsymptotics

/-- Complement identity `1 - thresholdRatio k α = (1 - α) / (1 + (k - 1) * α)`. -/
lemma one_sub_thresholdRatio {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 ≤ α) :
    1 - thresholdRatio k α = (1 - α) / (1 + ((k : ℝ) - 1) * α) := by
  rw [thresholdRatio_def, one_sub_div (one_add_sub_one_mul_pos hk hα0).ne']
  congr 1; ring

/-- Exact rational error formula for `thresholdRatio (2 ^ h) α` around its first-order expansion
`1 - ((1 - α) / α) * 2 ^ (-h)`. -/
theorem thresholdRatio_two_pow_sub (h : ℕ) {α : ℝ} (hα0 : 0 < α) :
    thresholdRatio (2 ^ h) α - (1 - ((1 - α) / α) * (2 : ℝ) ^ (-(h : ℤ))) =
      (1 - α) ^ 2 / ((2 : ℝ) ^ h * α * (1 + ((2 : ℝ) ^ h - 1) * α)) := by
  have hk : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by norm_num)
  have hsub := one_sub_thresholdRatio hk hα0.le
  rw [Nat.cast_pow, Nat.cast_ofNat] at hsub
  have hden1 : (2 : ℝ) ^ h * α ≠ 0 := mul_ne_zero (pow_ne_zero h (by norm_num)) hα0.ne'
  have hden2 : 1 + ((2 : ℝ) ^ h - 1) * α ≠ 0 := by
    have := (one_add_sub_one_mul_pos hk hα0.le).ne'
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  have hrew : thresholdRatio (2 ^ h) α - (1 - ((1 - α) / α) * (2 : ℝ) ^ (-(h : ℤ))) =
      (1 - α) / ((2 : ℝ) ^ h * α) - (1 - α) / (1 + ((2 : ℝ) ^ h - 1) * α) := by
    have hthr : thresholdRatio (2 ^ h) α = 1 - (1 - α) / (1 + ((2 : ℝ) ^ h - 1) * α) := by linarith
    rw [hthr, zpow_neg, zpow_natCast, div_eq_mul_inv (1 - α) α,
      div_eq_mul_inv (1 - α) ((2 : ℝ) ^ h * α), mul_inv]
    ring
  rw [hrew, div_sub_div _ _ hden1 hden2]
  congr 1; ring

/-- Explicit two-sided quadratic-error bounds for `thresholdRatio (2 ^ h) α` on `α ∈ (0, 1]`. -/
theorem thresholdRatio_two_pow_bounds (h : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 - ((1 - α) / α) * (2 : ℝ) ^ (-(h : ℤ)) ≤ thresholdRatio (2 ^ h) α ∧
      thresholdRatio (2 ^ h) α ≤
        1 - ((1 - α) / α) * (2 : ℝ) ^ (-(h : ℤ)) +
          ((1 - α) / α) ^ 2 * (2 : ℝ) ^ (-2 * (h : ℤ)) := by
  have herr := thresholdRatio_two_pow_sub h hα0
  have h2h_pos : (0 : ℝ) < (2 : ℝ) ^ h := pow_pos (by norm_num) h
  have h2h_α_pos : 0 < (2 : ℝ) ^ h * α := mul_pos h2h_pos hα0
  have hden_ge : (2 : ℝ) ^ h * α ≤ 1 + ((2 : ℝ) ^ h - 1) * α := by linarith
  have hnonneg : 0 ≤ (1 - α) ^ 2 / ((2 : ℝ) ^ h * α * (1 + ((2 : ℝ) ^ h - 1) * α)) :=
    div_nonneg (sq_nonneg _) (mul_pos h2h_α_pos (lt_of_lt_of_le h2h_α_pos hden_ge)).le
  have hprod_ge : ((2 : ℝ) ^ h * α) ^ 2 ≤ (2 : ℝ) ^ h * α * (1 + ((2 : ℝ) ^ h - 1) * α) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hden_ge h2h_α_pos.le
  have hupper : (1 - α) ^ 2 / ((2 : ℝ) ^ h * α * (1 + ((2 : ℝ) ^ h - 1) * α)) ≤
      ((1 - α) / α) ^ 2 * (2 : ℝ) ^ (-2 * (h : ℤ)) := by
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos h2h_α_pos) hprod_ge).trans_eq ?_
    rw [show -2 * (h : ℤ) = -((2 * h : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      mul_comm 2 h, pow_mul, div_pow, mul_pow, ← div_eq_mul_inv, div_div]
    ring
  constructor <;> linarith

/-- First-order asymptotic expansion for `2 ^ h` extractors: for every `α ∈ (0, 1]`,
`thresholdRatio (2 ^ h) α - (1 - ((1 - α) / α) * 2 ^ (-h)) = o(2 ^ (-h))` as `h → ∞`. -/
theorem thresholdRatio_two_pow_isLittleO {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (fun h : ℕ ↦ thresholdRatio (2 ^ h) α - (1 - ((1 - α) / α) * (2 : ℝ) ^ (-(h : ℤ)))) =o[atTop]
      (fun h : ℕ ↦ (2 : ℝ) ^ (-(h : ℤ))) := by
  rw [isLittleO_iff]
  intro c hc
  rw [eventually_atTop]
  set K : ℝ := ((1 - α) / α) ^ 2
  obtain ⟨H, hH⟩ := exists_nat_gt (K / c)
  refine ⟨H, fun h hh ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := thresholdRatio_two_pow_bounds h hα0 hα1
  have hz_pos : 0 < (2 : ℝ) ^ (-(h : ℤ)) := zpow_pos (by norm_num) _
  have hz_split : (2 : ℝ) ^ (-2 * (h : ℤ)) = (2 : ℝ) ^ (-(h : ℤ)) * (2 : ℝ) ^ (-(h : ℤ)) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; omega
  have hK_lt : K * (2 : ℝ) ^ (-(h : ℤ)) ≤ c := by
    have hh_r : (H : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hpow_r : (h : ℝ) < (2 : ℝ) ^ h := by exact_mod_cast Nat.lt_two_pow_self (n := h)
    have hh_gt : K / c < (2 : ℝ) ^ h := (hH.trans_le hh_r).trans hpow_r
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact (div_le_iff₀ (pow_pos (by norm_num) h)).mpr (by linarith [(div_lt_iff₀ hc).mp hh_gt])
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hz_pos.le]
  calc
    thresholdRatio (2 ^ h) α - (1 - ((1 - α) / α) * (2 : ℝ) ^ (-(h : ℤ)))
      ≤ K * ((2 : ℝ) ^ (-(h : ℤ)) * (2 : ℝ) ^ (-(h : ℤ))) := by
        rw [← hz_split]; dsimp [K]; linarith
    _ = (K * (2 : ℝ) ^ (-(h : ℤ))) * (2 : ℝ) ^ (-(h : ℤ)) := by ring
    _ ≤ c * (2 : ℝ) ^ (-(h : ℤ)) := mul_le_mul_of_nonneg_right hK_lt hz_pos.le

/-- Comparison with the Vereshchagin–Vyugin / Zimand constant-advice bound: for every `h : ℕ` and
`α ∈ [0, 1]`, `thresholdRatio (2 ^ h) α ≤ 1 - (1 - α) / (2 ^ (h + 1) - 1)`. -/
theorem thresholdRatio_two_pow_le_vv (h : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    thresholdRatio (2 ^ h) α ≤ 1 - (1 - α) / ((2 : ℝ) ^ (h + 1) - 1) := by
  have hk : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by norm_num)
  have hsub := one_sub_thresholdRatio hk hα.1
  have hden1 : 0 < 1 + (((2 ^ h : ℕ) : ℝ) - 1) * α := one_add_sub_one_mul_pos hk hα.1
  have h2h_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
  have hden_le : 1 + (((2 ^ h : ℕ) : ℝ) - 1) * α ≤ (2 : ℝ) ^ (h + 1) - 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]; nlinarith [hα.2]
  have hdiv := div_le_div_of_nonneg_left (sub_nonneg.mpr hα.2) hden1 hden_le
  linarith

/-- Strict improvement of `thresholdRatio (2 ^ h) α` over `1 - (1 - α) / (2 ^ (h + 1) - 1)` for
all `h ≥ 1` and `α ∈ (0, 1)`. -/
theorem thresholdRatio_two_pow_lt_vv {h : ℕ} (hh : 1 ≤ h) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    thresholdRatio (2 ^ h) α < 1 - (1 - α) / ((2 : ℝ) ^ (h + 1) - 1) := by
  have hk : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by norm_num)
  have hsub := one_sub_thresholdRatio hk hα0.le
  have hden1 : 0 < 1 + (((2 ^ h : ℕ) : ℝ) - 1) * α := one_add_sub_one_mul_pos hk hα0.le
  have h2h_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ h := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hh
  have hden_lt : 1 + (((2 ^ h : ℕ) : ℝ) - 1) * α < (2 : ℝ) ^ (h + 1) - 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]; nlinarith
  have hdiv := div_lt_div_of_pos_left (sub_pos.mpr hα1) hden1 hden_lt
  linarith

end ThresholdAsymptotics

section UnboundedAdviceTheorem

private lemma plainComplexityNatCond_add_const_le (D : ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, plainComplexityNatCond n (natAsString (n + D)) ≤ c := by
  classical
  let M : List Bool → List Bool →. List Bool := fun _ y ↦ Part.some (y.drop D)
  have hM : IsPlainMachine M := isPlainMachine_iff.mpr
    ((Primrec.list_drop.comp (Primrec.const D) Primrec.snd).to_comp.partrec)
  obtain ⟨π, hπ⟩ := universal_univPlainMachine hM
  refine ⟨π.length, fun n ↦ ?_⟩
  rw [plainComplexityNatCond_def, plainComplexityCond_def]
  refine Nat.find_min' _ ⟨π, by simp, ?_⟩
  have h1 := hπ [] (natAsString (n + D))
  simp only [List.append_nil, M] at h1
  rw [h1]; simp [natAsString_def, List.drop_replicate]

/-- Unbounded-advice Kolmogorov extraction with `(f n - n) / 2 ^ (h n)` loss: for any computable
functions `f, h : ℕ → ℕ` with `n ≤ f n` for all `n` and `n ↦ (f n, h n)` injective, there exist a
total computable binary function `E` and `d : ℕ` such that whenever `|x| = f n`, every advice `a`
of length `h n` yields `|E x a| = n`, and if `n + d ≤ C(x)` then some `a` of length `h n`
satisfies `n - (f n - n) / 2 ^ (h n) - d ≤ C(E x a)`. -/
theorem thm_unbounded_advice {f h : ℕ → ℕ}
    (hf : Computable f) (hh : Computable h) (hge : ∀ n, n ≤ f n)
    (hinj : Function.Injective (fun n ↦ (f n, h n))) :
    ∃ (E : List Bool → List Bool → List Bool) (d : ℕ),
      Computable₂ E ∧
      ∀ (n : ℕ) (x : List Bool), x.length = f n →
        (∀ a : List Bool, a.length = h n → (E x a).length = n) ∧
        ((n : ℝ) + (d : ℝ) ≤ (plainComplexity x : ℝ) →
          ∃ a : List Bool, a.length = h n ∧
            (n : ℝ) - ((f n - n : ℕ) : ℝ) / ((2 ^ h n : ℕ) : ℝ) - (d : ℝ) ≤
              (plainComplexity (E x a) : ℝ)) := by
  classical
  obtain ⟨coord, hcoord_comp, hcoord_lt, hcoord_good⟩ :=
    exists_computable_good_tupleGraph hf hh hge
  let matchPred : (ℕ × ℕ) → ℕ → Bool := fun p m ↦ decide ((f m = p.1 ∧ h m = p.2) ∨ p.1 < m)
  have hmatch_comp : Computable₂ matchPred := by
    have h1 : Computable (fun q : (ℕ × ℕ) × ℕ ↦ decide (f q.2 = q.1.1)) :=
      Primrec.eq.decide.to_comp.comp (hf.comp Computable.snd)
        (Computable.fst.comp Computable.fst)
    have h2 : Computable (fun q : (ℕ × ℕ) × ℕ ↦ decide (h q.2 = q.1.2)) :=
      Primrec.eq.decide.to_comp.comp (hh.comp Computable.snd)
        (Computable.snd.comp Computable.fst)
    have h3 : Computable (fun q : (ℕ × ℕ) × ℕ ↦ decide (q.1.1 < q.2)) :=
      Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd
    have hm1 : Computable (fun q : (ℕ × ℕ) × ℕ ↦ matchPred q.1 q.2) :=
      (Primrec.or.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3).of_eq fun ⟨p, m⟩ ↦ by
        dsimp [matchPred]
        by_cases a : f m = p.1 <;> by_cases b : h m = p.2 <;> by_cases c : p.1 < m <;>
          simp [a, b, c]
    exact hm1.to₂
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
    have hn_p : Computable (fun p : List Bool × List Bool ↦ recoverN (p.1.length, p.2.length)) :=
      hrec_comp.comp ((Primrec.list_length.to_comp.comp Computable.fst).pair
        (Primrec.list_length.to_comp.comp Computable.snd))
    have he_p := Primrec.nat_mod.to_comp.comp (primrec_ofBits.to_comp.comp Computable.fst)
      (primrec_pow.to_comp.comp (Computable.const 2) (hf.comp hn_p))
    have hj_p := Primrec.nat_mod.to_comp.comp (primrec_ofBits.to_comp.comp Computable.snd)
      (primrec_pow.to_comp.comp (Computable.const 2) (hh.comp hn_p))
    exact (primrec_padBits.to_comp.comp hn_p (hcoord_comp.comp ((hn_p.pair he_p).pair hj_p))).to₂
  let ψ : ℕ → ℝ := fun n ↦ (n : ℝ) - ((f n - n : ℕ) : ℝ) / ((2 ^ h n : ℕ) : ℝ)
  let V : ℕ → Set (List Bool) := fun n ↦
    {x : List Bool | x.length = f n ∧
      ∀ j : Fin (2 ^ h n), (plainComplexity (E x (padBits (h n) j.1)) : ℝ) < ψ n - 1}
  have hlow_iff : ∀ (n : ℕ) (y : List Bool),
      (plainComplexity y : ℝ) < ψ n - 1 ↔
        ∃ q : List Bool, y ∈ univPlainMachine q [] ∧
          (q.length + 1) * 2 ^ h n + (f n - n) < n * 2 ^ h n := fun n y ↦ by
    have hk_pos : (0 : ℝ) < ((2 ^ h n : ℕ) : ℝ) := by positivity
    have harith : ∀ m : ℕ,
        (m : ℝ) < ψ n - 1 ↔ (m + 1) * 2 ^ h n + (f n - n) < n * 2 ^ h n := fun m ↦ by
      dsimp [ψ]
      constructor <;> intro hlt
      · have hmul := mul_lt_mul_of_pos_right
          (show (m : ℝ) + 1 + ((f n - n : ℕ) : ℝ) / ((2 ^ h n : ℕ) : ℝ) < (n : ℝ) by linarith)
          hk_pos
        rw [add_mul, div_mul_cancel₀ _ hk_pos.ne'] at hmul
        exact_mod_cast hmul
      · have hlt_r : (((m + 1) * 2 ^ h n + (f n - n) : ℕ) : ℝ) < ((n * 2 ^ h n : ℕ) : ℝ) := by
          exact_mod_cast hlt
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hlt_r
        have hdiv := div_lt_div_of_pos_right hlt_r hk_pos
        rw [add_div, mul_div_cancel_right₀ _ hk_pos.ne', mul_div_cancel_right₀ _ hk_pos.ne'] at hdiv
        linarith
    refine ⟨fun hlt ↦ ?_, fun ⟨q, hqmem, hqlt⟩ ↦ ?_⟩
    · obtain ⟨q, hqlen, hqmem⟩ := exists_prog_plainComplexity y
      exact ⟨q, hqmem, hqlen.symm ▸ (harith (plainComplexity y)).mp hlt⟩
    · have hle : plainComplexity y ≤ q.length := by
        rw [plainComplexity_def, plainComplexityCond_def]; exact Nat.find_min' _ ⟨q, rfl, hqmem⟩
      have := Nat.mul_le_mul_right (2 ^ h n) (Nat.add_le_add_right hle 1)
      exact (harith (plainComplexity y)).mpr (by omega)
  have hRE_single : REPred (fun p : (ℕ × List Bool) × ℕ ↦
      (plainComplexity (E p.1.2 (padBits (h p.1.1) p.2)) : ℝ) < ψ p.1.1 - 1) := by
    have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
    have hq_pred : REPred (fun s : ((ℕ × List Bool) × ℕ) × List Bool ↦
        E s.1.1.2 (padBits (h s.1.1.1) s.1.2) ∈ univPlainMachine s.2 [] ∧
          (s.2.length + 1) * 2 ^ h s.1.1.1 + (f s.1.1.1 - s.1.1.1) < s.1.1.1 * 2 ^ h s.1.1.1) := by
      have hy : Computable (fun s : ((ℕ × List Bool) × ℕ) × List Bool ↦
          E s.1.1.2 (padBits (h s.1.1.1) s.1.2)) :=
        hE_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
          (primrec_padBits.to_comp.comp
            (hh.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
            (Computable.snd.comp Computable.fst))
      have hn_s : Computable (fun s : ((ℕ × List Bool) × ℕ) × List Bool ↦ s.1.1.1) :=
        Computable.fst.comp (Computable.fst.comp Computable.fst)
      have h2hn_s := primrec_pow.to_comp.comp (Computable.const 2) (hh.comp hn_s)
      have hlhs_s := Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp
          (Primrec.succ.to_comp.comp (Primrec.list_length.to_comp.comp Computable.snd)) h2hn_s)
        (Primrec.nat_sub.to_comp.comp (hf.comp hn_s) hn_s)
      have hlt_bool : Computable (fun s : ((ℕ × List Bool) × ℕ) × List Bool ↦
          decide ((s.2.length + 1) * 2 ^ h s.1.1.1 + (f s.1.1.1 - s.1.1.1) <
            s.1.1.1 * 2 ^ h s.1.1.1)) :=
        Primrec.nat_lt.decide.to_comp.comp hlhs_s (Primrec.nat_mul.to_comp.comp hn_s h2hn_s)
      have hboth := Primrec.and.to_comp.comp
        (Primrec.eq.decide.to_comp.comp Computable.snd (hy.comp Computable.fst))
        (hlt_bool.comp Computable.fst)
      have hcheck : Partrec (fun s : ((ℕ × List Bool) × ℕ) × List Bool ↦
          (univPlainMachine s.2 []).bind fun out ↦
            bif decide (out = E s.1.1.2 (padBits (h s.1.1.1) s.1.2)) &&
                decide ((s.2.length + 1) * 2 ^ h s.1.1.1 + (f s.1.1.1 - s.1.1.1) <
                  s.1.1.1 * 2 ^ h s.1.1.1)
            then Part.some () else Part.none) :=
        (Partrec₂.comp hU Computable.snd (Computable.const [])).bind
          (Partrec.cond hboth (Computable.const ()).partrec (Partrec.const' Part.none))
      refine hcheck.dom_re.of_eq fun s ↦ ?_
      rw [Part.bind_dom]
      refine ⟨fun ⟨hdom, hcond⟩ ↦ ?_, fun ⟨hmem, hlt⟩ ↦ ?_⟩
      · by_cases heq :
            (univPlainMachine s.2 []).get hdom = E s.1.1.2 (padBits (h s.1.1.1) s.1.2) <;>
          by_cases hlt : (s.2.length + 1) * 2 ^ h s.1.1.1 + (f s.1.1.1 - s.1.1.1) <
            s.1.1.1 * 2 ^ h s.1.1.1
        · exact ⟨heq ▸ Part.get_mem hdom, hlt⟩
        all_goals simp [heq, hlt] at hcond
      · have hdom : (univPlainMachine s.2 []).Dom := Part.dom_iff_mem.mpr ⟨_, hmem⟩
        exact ⟨hdom, by simp [Part.mem_unique (Part.get_mem hdom) hmem, hlt]⟩
    obtain ⟨step1, hstep1, hspec1⟩ := rePred_iff_exists_primrec₂_bool.mp hq_pred
    exact rePred_iff_exists_primrec₂_bool.mpr
      ⟨fun a t ↦ step1 (a, (Encodable.decode₂ (List Bool) t.unpair.1).getD []) t.unpair.2,
        hstep1.comp (Primrec.fst.pair (Primrec.option_getD.comp
          (Primrec.decode₂.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
          (Primrec.const []))) (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)),
        fun a ↦ by
          rw [hlow_iff]
          exact ⟨fun ⟨q, hq1, hq2⟩ ↦ let ⟨t₀, ht₀⟩ := (hspec1 (a, q)).mp ⟨hq1, hq2⟩
            ⟨Nat.pair (Encodable.encode q) t₀,
              by simpa [Nat.unpair_pair, Encodable.decode₂_encode] using ht₀⟩,
            fun ⟨t, ht⟩ ↦ ⟨_, (hspec1 _).mpr ⟨t.unpair.2, ht⟩⟩⟩⟩
  obtain ⟨stepV, hstepV, hspecV⟩ := rePred_iff_exists_primrec₂_bool.mp hRE_single
  have hRE_V : REPred (fun p : ℕ × List Bool ↦ p.2 ∈ V p.1) := by
    have hex_step : Primrec₂ (fun (pj : (ℕ × List Bool) × ℕ) (B : ℕ) ↦
        decide (0 < ((List.range (B + 1)).filter (stepV pj)).length)) :=
      (Primrec.nat_lt.comp (Primrec.const (0 : ℕ))
        (primrec_countLt (Primrec.succ.comp Primrec.snd)
          (hstepV.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).decide.to₂
    let allJ : (ℕ × List Bool) → ℕ → Bool := fun p B ↦
      decide (p.2.length = f p.1) &&
        decide ((((List.range (2 ^ h p.1)).filter fun j ↦
          decide (0 < ((List.range (B + 1)).filter (stepV (p, j))).length)).length) = 2 ^ h p.1)
    have hall_j : Computable₂ allJ := by
      have hp_fst : Computable (fun x : (ℕ × List Bool) × ℕ ↦ x.1) := Computable.fst
      have hlen_eq := Primrec.eq.decide.to_comp.comp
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
      exact (Primrec.and.to_comp.comp hlen_eq
        (Primrec.eq.decide.to_comp.comp hcomp_cnt h2h)).to₂
    refine ((Partrec.rfind hall_j.partrec₂).dom_re.of_eq fun p ↦ ?_)
    rw [Nat.rfind_dom]
    simp only [V, Set.mem_ofPred_eq]
    refine ⟨fun ⟨B, hB, _⟩ ↦ ?_, fun ⟨hlen, hall⟩ ↦ ?_⟩
    · have hB' : allJ p B = true := (Part.mem_some_iff.mp (hB : true ∈ Part.some (allJ p B))).symm
      dsimp only [allJ] at hB'
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, filter_range_length_eq_iff]
        at hB'
      refine ⟨hB'.1, fun j ↦ ?_⟩
      have hpos := hB'.2 j.1 j.2
      rw [decide_eq_true_iff, filter_range_length_eq_card, Finset.card_pos] at hpos
      obtain ⟨t, ht⟩ := hpos
      exact (hspecV (p, j.1)).mpr ⟨t, (Finset.mem_filter.mp ht).2⟩
    · choose ts hts using fun j : Fin (2 ^ h p.1) ↦ (hspecV (p, j.1)).mp (hall j)
      refine ⟨Finset.univ.sup ts, ?_, fun _ ↦ trivial⟩
      change true ∈ Part.some (allJ p (Finset.univ.sup ts))
      rw [Part.mem_some_iff]; symm; dsimp only [allJ]
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, filter_range_length_eq_iff]
      refine ⟨hlen, fun j hj ↦ ?_⟩
      rw [decide_eq_true_iff, filter_range_length_eq_card, Finset.card_pos]
      let jf : Fin (2 ^ h p.1) := ⟨j, hj⟩
      exact ⟨ts jf, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ jf))), hts jf⟩⟩
  have hfin_card_V : ∀ n : ℕ, (V n).Finite ∧ Nat.card (V n) ≤ 2 ^ (n + 6) := fun n ↦ by
    let G_n : Fin (2 ^ f n) → Fin (2 ^ h n) → Fin (2 ^ n) :=
      fun e j ↦ ⟨coord n e.1 j.1, hcoord_lt n e.1 j.1⟩
    let U_n : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun v : Fin (2 ^ n) ↦ (plainComplexity (padBits n v.1) : ℝ) < ψ n - 1
    have hUn_lt : (#U_n : ℝ) < (2 : ℝ) ^ (ψ n) := by
      let A_n : Finset (List Bool) := U_n.image (fun v : Fin (2 ^ n) ↦ padBits n v.1)
      have hinj_pad : Set.InjOn (fun v : Fin (2 ^ n) ↦ padBits n v.1)
          (U_n : Set (Fin (2 ^ n))) := fun v₁ _ v₂ _ hv ↦ Fin.ext <| by
        have := congrArg ofBits hv
        rwa [ofBits_padBits_of_lt v₁.2, ofBits_padBits_of_lt v₂.2] at this
      rw [← Finset.card_image_of_injOn hinj_pad]
      have hlt_A := fact_measureC_lt_real (A := A_n) fun σ hσ ↦ by
        rcases Finset.mem_image.mp hσ with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2
      simpa [A_n, sub_add_cancel] using hlt_A
    have hedge_le : tupleEdgeCount G_n U_n ≤ 2 ^ (n + 6) :=
      hcoord_good n U_n ((nat_lt_iff_rpow_advice_threshold n (f n) (h n) #U_n).mpr hUn_lt)
    rw [tupleEdgeCount_def] at hedge_le
    let S_good : Finset (Fin (2 ^ f n)) :=
      Finset.univ.filter fun e : Fin (2 ^ f n) ↦ ∀ j : Fin (2 ^ h n), G_n e j ∈ U_n
    let toEdge : V n → {e : Fin (2 ^ f n) // e ∈ S_good} := fun x ↦
      ⟨⟨ofBits x.1, x.2.1 ▸ ofBits_lt_two_pow_length x.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by
            have hxE : E x.1 (padBits (h n) j.1) = padBits n (coord n (ofBits x.1) j.1) := by
              dsimp only [E]
              rw [x.2.1, length_padBits, hrec_eq n,
                Nat.mod_eq_of_lt (x.2.1 ▸ ofBits_lt_two_pow_length x.1),
                ofBits_padBits_of_lt j.2, Nat.mod_eq_of_lt j.2]
            have hlt_x := x.2.2 j; rwa [hxE] at hlt_x⟩⟩⟩
    have htoEdge_inj : Function.Injective toEdge := fun x₁ x₂ hx ↦ Subtype.ext <| by
      have hof : ofBits x₁.1 = ofBits x₂.1 := congrArg (fun q ↦ q.1.1) hx
      rw [← padBits_length_ofBits x₁.1, ← padBits_length_ofBits x₂.1, x₁.2.1, x₂.2.1, hof]
    have : Finite (V n) := Finite.of_injective toEdge htoEdge_inj
    have hcardV : Nat.card (V n) ≤ #S_good := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using
        Nat.card_le_card_of_injective toEdge htoEdge_inj
    exact ⟨Set.toFinite (V n), hcardV.trans hedge_le⟩
  obtain ⟨c₁, hc₁⟩ := (prop_small_ce_sets hRE_V (k := fun n ↦ n + 6)
    (fun n _ ↦ (hfin_card_V n).1) (fun n _ ↦ (hfin_card_V n).2)).1
  obtain ⟨c₂, hc₂⟩ := plainComplexityNatCond_add_const_le 6
  let d : ℕ := 6 + 2 * c₂ + c₁ + 1
  refine ⟨E, d, hE_comp, fun n x hxlen ↦ ⟨fun a halen ↦ ?_, fun hCx ↦ ?_⟩⟩
  · dsimp only [E]; rw [hxlen, halen, hrec_eq n, length_padBits]
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨padBits (h 0) 0, length_padBits (h 0) 0, ?_⟩
      have hdiv_nn : 0 ≤ ((f 0 - 0 : ℕ) : ℝ) / ((2 ^ h 0 : ℕ) : ℝ) := by positivity
      have hC_nn : (0 : ℝ) ≤ (plainComplexity (E x (padBits (h 0) 0)) : ℝ) := by positivity
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
      linarith
    · have hx_notMem : x ∉ V n := fun hxV ↦ by
        have hlt : plainComplexity x < n + d := by
          have := hc₁ n hn_pos x hxV; have := hc₂ n; dsimp [d]; omega
        linarith [show (plainComplexity x : ℝ) < (n : ℝ) + (d : ℝ) by exact_mod_cast hlt]
      have hnot_all : ¬ ∀ j : Fin (2 ^ h n),
          (plainComplexity (E x (padBits (h n) j.1)) : ℝ) < ψ n - 1 :=
        fun hall ↦ hx_notMem ⟨hxlen, hall⟩
      push Not at hnot_all
      obtain ⟨j, hj⟩ := hnot_all
      refine ⟨padBits (h n) j.1, length_padBits (h n) j.1, ?_⟩
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by dsimp [d]; omega : 1 ≤ d)
      dsimp [ψ] at hj; linarith

/-- Specialization of `thm_unbounded_advice` when `f` itself is injective
(`Function.Injective f`). -/
theorem thm_unbounded_advice_of_injective {f h : ℕ → ℕ}
    (hf : Computable f) (hh : Computable h) (hge : ∀ n, n ≤ f n) (hinj : Function.Injective f) :
    ∃ (E : List Bool → List Bool → List Bool) (d : ℕ),
      Computable₂ E ∧
      ∀ (n : ℕ) (x : List Bool), x.length = f n →
        (∀ a : List Bool, a.length = h n → (E x a).length = n) ∧
        ((n : ℝ) + (d : ℝ) ≤ (plainComplexity x : ℝ) →
          ∃ a : List Bool, a.length = h n ∧
            (n : ℝ) - ((f n - n : ℕ) : ℝ) / ((2 ^ h n : ℕ) : ℝ) - (d : ℝ) ≤
              (plainComplexity (E x a) : ℝ)) :=
  thm_unbounded_advice hf hh hge fun _ _ hp ↦ hinj (congrArg Prod.fst hp)

/-- Non-vacuity witness for `thm_unbounded_advice` at `f n = 2 * n` and `h n = n`. -/
theorem thm_unbounded_advice_sanity_witness :
    Computable (fun n : ℕ ↦ 2 * n) ∧ Computable (fun n : ℕ ↦ n) ∧ (∀ n : ℕ, n ≤ 2 * n) ∧
      Function.Injective (fun n : ℕ ↦ (2 * n, n)) ∧
      ∃ (E : List Bool → List Bool → List Bool) (d : ℕ),
        Computable₂ E ∧
        ∀ (n : ℕ) (x : List Bool), x.length = 2 * n →
          (∀ a : List Bool, a.length = n → (E x a).length = n) ∧
          ((n : ℝ) + (d : ℝ) ≤ (plainComplexity x : ℝ) →
            ∃ a : List Bool, a.length = n ∧
              (n : ℝ) - ((2 * n - n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) - (d : ℝ) ≤
                (plainComplexity (E x a) : ℝ)) := by
  have hf : Computable (fun n : ℕ ↦ 2 * n) :=
    (Primrec.nat_mul.comp (Primrec.const (2 : ℕ)) Primrec.id).to_comp
  have hinj : Function.Injective (fun n : ℕ ↦ (2 * n, n)) := fun _ _ hp ↦ congrArg Prod.snd hp
  exact ⟨hf, Computable.id, fun n ↦ by omega, hinj,
    thm_unbounded_advice hf Computable.id (fun n ↦ by omega) hinj⟩

end UnboundedAdviceTheorem

section ErrataCounterexamples

/-- Counterexample showing `k ≤ 2 ^ n` is necessary for `k`-uniform hypergraphs on `Fin (2 ^ n)`:
when `2 ^ n < k`, every `k`-uniform `MultiHypergraph` on `Fin (2 ^ n)` has zero hyperedges. -/
theorem erratum_thm_main_pos_small_n {k n : ℕ} (hkn : 2 ^ n < k) {E : Type*}
    (G : MultiHypergraph (Fin (2 ^ n)) E) (hunif : G.IsUniform k) :
    G.edges = ∅ ∧ #G.edges = 0 := by
  have hempty : G.edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    have hcard : #(G.inc e) ≤ 2 ^ n := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (Finset.subset_univ (G.inc e))
    rw [hunif e he] at hcard; omega
  exact ⟨hempty, by simp [hempty]⟩

private def swapOddPow2 (n : ℕ) : ℕ :=
  if n % 2 = 1 ∧ 3 ≤ n then 2 ^ ((n - 1) / 2 + 2)
  else if 8 ≤ n ∧ 2 ^ Nat.log2 n = n then 2 * (Nat.log2 n - 2) + 1
  else n

private lemma involutive_swapOddPow2 : Function.Involutive swapOddPow2 := fun n ↦ by
  dsimp only [swapOddPow2]
  by_cases h1 : n % 2 = 1 ∧ 3 ≤ n
  · simp only [h1, and_self, ite_true]
    set m : ℕ := (n - 1) / 2
    have hy8 : 8 ≤ 2 ^ (m + 2) :=
      (by norm_num : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hy_even : ¬ (2 ^ (m + 2) % 2 = 1 ∧ 3 ≤ 2 ^ (m + 2)) := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; omega
    have hlog : Nat.log2 (2 ^ (m + 2)) = m + 2 := Nat.log2_two_pow
    simp only [hy_even, ite_false, hy8, hlog, and_self, ite_true]
    omega
  · simp only [h1, ite_false]
    by_cases h2 : 8 ≤ n ∧ 2 ^ Nat.log2 n = n
    · simp only [h2, and_self, ite_true]
      have hr3 : 3 ≤ Nat.log2 n := by
        by_contra hlt
        have : 2 ^ Nat.log2 n ≤ 4 :=
          (Nat.pow_le_pow_right (by norm_num) (by omega : Nat.log2 n ≤ 2)).trans (by norm_num)
        omega
      have hodd : (2 * (Nat.log2 n - 2) + 1) % 2 = 1 ∧ 3 ≤ 2 * (Nat.log2 n - 2) + 1 := by omega
      simp only [hodd, and_self, ite_true,
        show (2 * (Nat.log2 n - 2) + 1 - 1) / 2 + 2 = Nat.log2 n by omega, h2.2]
    · simp only [h1, h2, ite_false]

private lemma computable_swapOddPow2 : Computable swapOddPow2 := by
  have hc1 := ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const (2 : ℕ)))
    (Primrec.const (1 : ℕ))).and (Primrec.nat_le.comp (Primrec.const (3 : ℕ))
      Primrec.id)).decide.to_comp
  have hb1 := primrec_pow.to_comp.comp (Computable.const 2) (Primrec.nat_add.to_comp.comp
    (Primrec.nat_div.to_comp.comp (Primrec.nat_sub.to_comp.comp Computable.id (Computable.const 1))
      (Computable.const 2)) (Computable.const 2))
  have hc2 := Primrec.and.to_comp.comp
    (Primrec.nat_le.comp (Primrec.const (8 : ℕ)) Primrec.id).decide.to_comp
    (Primrec.eq.decide.to_comp.comp
      (primrec_pow.to_comp.comp (Computable.const 2) computable_log2) Computable.id)
  have hb2 := Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_sub.to_comp.comp computable_log2 (Computable.const 2)))
  refine (Computable.cond hc1 hb1 (Computable.cond hc2 hb2 Computable.id)).of_eq fun n ↦ ?_
  dsimp only [swapOddPow2]
  by_cases h1 : n % 2 = 1 ∧ 3 ≤ n <;> by_cases h2 : 8 ≤ n ∧ 2 ^ Nat.log2 n = n <;> simp [h1, h2]

/-- Counterexample showing `α < 1` is necessary in `rem_lower_bound_for_f`, `rem_lb2`, and
`thm_sqrt_deviation`: at `(α, β) = (1, 1)` and `k = 1`, a computable bijection `f : ℕ → ℕ`, total
computable `Γ : Fin 1 → List Bool → List Bool`, and `d : ℕ` witness `(1, 1) ∈ EXT 1 ⊆ EXTp 1`, yet
`f(n) ≥ (β / α) * n - C` fails for every constant `C`. -/
theorem erratum_rem_lb_alpha_eq_one :
    ∃ (f : ℕ → ℕ) (Γ : Fin 1 → List Bool → List Bool) (d : ℕ),
      Computable f ∧ Function.Injective f ∧ (∀ i : Fin 1, Computable (Γ i)) ∧
      (∀ (n : ℕ) (σ : List Bool), σ.length = f n →
        (∀ i : Fin 1, (Γ i σ).length = n) ∧
        ((1 : ℝ) * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
          ∃ i : Fin 1, (1 : ℝ) * ((Γ i σ).length : ℝ) - (d : ℝ) ≤
            (plainComplexity (Γ i σ) : ℝ))) ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, ((1 : ℝ) / (1 : ℝ)) * (n : ℝ) - C ≤ (f n : ℝ) := by
  let M_id : List Bool → List Bool →. List Bool := fun p _ ↦ Part.some p
  have hM_id : IsPlainMachine M_id := isPlainMachine_iff.mpr Computable.fst.partrec
  obtain ⟨c_len, hc_len⟩ := plainComplexity_le_of_isPlainMachine hM_id
  let d : ℕ := c_len + 1
  let Γ : Fin 1 → List Bool → List Bool := fun _ σ ↦ natAsString (swapOddPow2 σ.length)
  refine ⟨swapOddPow2, Γ, d, computable_swapOddPow2, involutive_swapOddPow2.injective,
    fun _ ↦ computable_natAsString.comp (computable_swapOddPow2.comp Primrec.list_length.to_comp),
    fun n σ hlen ↦ ⟨fun _ ↦ by simp [Γ, hlen, involutive_swapOddPow2 n, length_natAsString],
      fun hC ↦ ?_⟩, ?_⟩
  · have hle : (plainComplexity σ : ℝ) ≤ (σ.length : ℝ) + (c_len : ℝ) := by
      exact_mod_cast hc_len σ σ (by simp [M_id])
    have hd_r : (d : ℝ) = (c_len : ℝ) + 1 := by dsimp [d]; push_cast; ring
    linarith
  · rintro ⟨C, hC⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (|C| + 1)
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) < (m : ℝ) := by linarith [abs_nonneg C]
      exact_mod_cast this.le
    let n : ℕ := 2 ^ (m + 2)
    have hodd : (2 * m + 1) % 2 = 1 ∧ 3 ≤ 2 * m + 1 := by omega
    have heq : swapOddPow2 (2 * m + 1) = n := by
      dsimp only [swapOddPow2, n]
      simp only [hodd, and_self, ite_true]
      congr 1; omega
    have hfn : swapOddPow2 n = 2 * m + 1 := by simpa [heq] using involutive_swapOddPow2 (2 * m + 1)
    have hpow : 4 * (m + 1) ≤ n := by
      have : m + 1 ≤ 2 ^ m := Nat.succ_le_of_lt Nat.lt_two_pow_self
      dsimp [n]; rw [pow_add]; norm_num; omega
    have hbound := hC n
    rw [div_one, one_mul, hfn, show ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 by push_cast; ring]
      at hbound
    have hpow_r : 4 * ((m : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hpow
    linarith [le_abs_self C]

private lemma three_mul_le_two_pow : ∀ m ≥ 6, 3 * m ≤ 2 ^ m
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h => absurd h (by decide)
  | 6, _ => by norm_num
  | m + 7, _ => by
    have ih := three_mul_le_two_pow (m + 6) (by omega)
    rw [show m + 7 = (m + 6) + 1 by omega, pow_succ]
    omega

/-- Counterexample showing `0 < α` is necessary in `thm_sqrt_deviation`: at `(α, β) = (0, 0)` and
`k = 1`, `thresholdRatio 1 0 ≤ 0` holds and `f n = 2 ^ n`, `Γ _ σ = 0 ^ ⌊log₂ |σ|⌋`, `d = 0`
witness `(0, 0) ∈ EXT 1 ⊆ EXTp 1`, while `f(n) ≤ (k / (1 + (k - 1) * α)) * n + √n + C` fails. -/
theorem erratum_prop_sqrt_deviation_alpha_eq_zero :
    thresholdRatio 1 0 ≤ 0 ∧
      ∃ (f : ℕ → ℕ) (Γ : Fin 1 → List Bool → List Bool),
        Computable f ∧ Function.Injective f ∧ (∀ i : Fin 1, Computable (Γ i)) ∧
        (∀ (n : ℕ) (σ : List Bool), σ.length = f n →
          (∀ i : Fin 1, (Γ i σ).length = n) ∧
          ((0 : ℝ) * (σ.length : ℝ) + (0 : ℝ) ≤ (plainComplexity σ : ℝ) →
            ∃ i : Fin 1, (0 : ℝ) * ((Γ i σ).length : ℝ) - (0 : ℝ) ≤
              (plainComplexity (Γ i σ) : ℝ))) ∧
        ¬ ∃ C : ℝ, ∀ n : ℕ,
          (f n : ℝ) ≤ ((1 : ℝ) / (1 + ((1 : ℝ) - 1) * 0)) * (n : ℝ) + Real.sqrt (n : ℝ) + C := by
  refine ⟨by simp, fun n ↦ 2 ^ n, fun _ σ ↦ natAsString (Nat.log2 σ.length),
    primrec_pow.to_comp.comp (Computable.const 2) Computable.id,
    Nat.pow_right_injective (by norm_num),
    fun _ ↦ computable_natAsString.comp (computable_log2.comp Primrec.list_length.to_comp),
    fun n σ hlen ↦ ⟨fun _ ↦ by simp [hlen, Nat.log2_two_pow, length_natAsString],
      fun _ ↦ ⟨0, by simp⟩⟩, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (|C| + 6)
  have hbound := hC m
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith [abs_nonneg C]
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]; nlinarith
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hm_ge6 : 6 ≤ m := by
    have : (6 : ℝ) < (m : ℝ) := by linarith [abs_nonneg C]
    exact_mod_cast this.le
  have h2m_r : 3 * (m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast three_mul_le_two_pow m hm_ge6
  simp only [sub_self, zero_mul, add_zero, div_one, one_mul] at hbound
  linarith [le_abs_self C]

/-- Counterexample showing nonemptiness of `D n` is necessary in `lem_negative_partial_two`: for
the computable empty sequence `D n = ∅`, no witness `x ∈ D n` exists. -/
theorem erratum_lem_negative_partial_two_empty :
    ∃ (D : ℕ → Finset (List Bool)) (Γ : Fin 1 → List Bool →. List Bool) (φ : ℕ → ℕ),
      ComputablePred (fun p : ℕ × List Bool ↦ p.2 ∈ D p.1) ∧
      (∀ i : Fin 1, Partrec (Γ i)) ∧
      (∀ (i : Fin 1) (n : ℕ) (x τ : List Bool), x ∈ D n → τ ∈ Γ i x → τ.length = n) ∧
      (∀ n : ℕ, φ n ≤ n) ∧
      ¬ ∃ d : ℕ, ∀ n : ℕ, ∃ x ∈ D n, ∀ i : Fin 1,
        ¬ (Γ i x).Dom ∨ ∀ y ∈ Γ i x, plainComplexity y < φ n + d := by
  refine ⟨fun _ ↦ ∅, fun _ _ ↦ Part.none, fun _ ↦ 0,
    ⟨inferInstance, (Computable.const false).of_eq fun _ ↦ by simp⟩,
    fun _ ↦ Partrec.const' Part.none, fun _ _ _ _ hx _ ↦ False.elim (Finset.notMem_empty _ hx),
    fun _ ↦ Nat.zero_le _, ?_⟩
  rintro ⟨_, hd⟩; obtain ⟨x, hx, _⟩ := hd 0; exact Finset.notMem_empty x hx

/-- Necessity of injectivity of `n ↦ (f n, h n)` for unbounded-advice extraction: if any binary
function `E` outputs strings of length `n` whenever `|x| = f n` and `|a| = h n`, then
`n ↦ (f n, h n)` is injective. -/
theorem injective_pair_of_advice_length {f h : ℕ → ℕ}
    (hex : ∃ E : List Bool → List Bool → List Bool,
      ∀ (n : ℕ) (x a : List Bool), x.length = f n → a.length = h n → (E x a).length = n) :
    Function.Injective (fun n ↦ (f n, h n)) := by
  obtain ⟨E, hE⟩ := hex
  intro n₁ n₂ hp
  have hf_eq : f n₁ = f n₂ := congrArg Prod.fst hp
  have hh_eq : h n₁ = h n₂ := congrArg Prod.snd hp
  let x := List.replicate (f n₁) false
  let a := List.replicate (h n₁) false
  have h1 := hE n₁ x a List.length_replicate List.length_replicate
  have h2 := hE n₂ x a (by dsimp [x]; rw [List.length_replicate, hf_eq])
    (by dsimp [a]; rw [List.length_replicate, hh_eq])
  exact h1.symm.trans h2

/-- Counterexample showing injectivity of `n ↦ (f n, h n)` is necessary in `thm_unbounded_advice`
and `thm_zimand_unbounded_advice`: explicit computable functions `f, h : ℕ → ℕ` satisfying
`∀ n, n ≤ f n`, `log (f n / n) = o(h n)`, and `Tendsto h atTop atTop` for which no function
`E : List Bool → List Bool → List Bool` can satisfy `|E x a| = n` whenever `|x| = f n` and
`|a| = h n`. -/
theorem erratum_thm_unbounded_advice_non_injective :
    ∃ f h : ℕ → ℕ,
      Computable f ∧ Computable h ∧ (∀ n : ℕ, n ≤ f n) ∧
      (fun n : ℕ ↦ Real.log ((f n : ℝ) / (n : ℝ))) =o[atTop] (fun n : ℕ ↦ (h n : ℝ)) ∧
      Tendsto h atTop atTop ∧
      ¬ ∃ E : List Bool → List Bool → List Bool,
        ∀ (n : ℕ) (x a : List Bool), x.length = f n → a.length = h n → (E x a).length = n := by
  let f : ℕ → ℕ := fun n ↦ if n = 1 then 2 else n
  have hf : Computable f := (Computable.cond
    (Primrec.eq.comp Primrec.id (Primrec.const (1 : ℕ))).decide.to_comp
    (Computable.const 2) Computable.id).of_eq fun n ↦ by
      dsimp [f]; by_cases hn : n = 1 <;> simp [hn]
  have hlog : (fun n : ℕ ↦ Real.log ((f n : ℝ) / (n : ℝ))) =o[atTop] (fun n : ℕ ↦ (f n : ℝ)) := by
    rw [isLittleO_iff]
    intro ε _
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hfn : f n = n := by dsimp [f]; split_ifs <;> omega
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [hfn, div_self hn0, Real.log_one, norm_zero]
    positivity
  have htend : Tendsto f atTop atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr
      ⟨max B 2, fun n hn ↦ by dsimp [f]; split_ifs <;> omega⟩
  refine ⟨f, f, hf, hf, fun n ↦ by dsimp [f]; split_ifs <;> omega, hlog, htend, fun hex ↦ ?_⟩
  exact absurd (injective_pair_of_advice_length hex (a₁ := 1) (a₂ := 2) rfl) (by decide)

end ErrataCounterexamples

end Papers.arxiv_1806_05936

end
