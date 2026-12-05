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

public import Papers.arxiv_1806_05936.PartialExtractors
public import Papers.arxiv_1806_05936.TotalNegative
public import Papers.arxiv_1806_05936.ZimandAdvice

import PaperLib.Computability.ComputableAnalysis.CauchyReal
import Mathlib.Tactic.Positivity

/-!
# Main Characterizations and Constant-Advice Bounds

This module assembles the headline characterizations and constant-advice optimality theorems of
`arXiv:1806.05936v1`:

- `Papers.arxiv_1806_05936.thm_main_total` and
  `Papers.arxiv_1806_05936.mem_EXT_iff_characterization`: Theorem 1.7 (`thm:main-total`),
  complete characterization of `EXT k` across all `k ≥ 1` and `α, β ∈ [0, 1]`.
- `Papers.arxiv_1806_05936.thm_main_partial` and
  `Papers.arxiv_1806_05936.mem_EXTp_iff_characterization`: Theorem 1.10 (`thm:main-partial`),
  complete characterization of `EXTp k` across all `k ≥ 1` and `α, β ∈ [0, 1]` (with the `k = 1`
  direction typo `α ≤ β` repaired to `β ≤ α`).
- `Papers.arxiv_1806_05936.thm_vv_improved`,
  `Papers.arxiv_1806_05936.thm_vv_improved_linear`, and
  `Papers.arxiv_1806_05936.thm_vv_improved_tight`: Theorem 5.1 (`thm:vv-improved`), tight
  constant-advice rate bound `β ≤ thresholdRatio (2 ^ h) α = 1 - ((1 - α) / α) * 2 ^ (-h) +
  o(2 ^ (-h))` and matching achievability.
- `Papers.arxiv_1806_05936.thm_vv`: Theorem 1.4 (`thm:vv`, Vereshchagin–Vyugin / Zimand),
  deduced directly from `thm_vv_improved` and `thresholdRatio_two_pow_le_vv`.
- `Papers.arxiv_1806_05936.erratum_thm_main_partial_k_eq_one` and intended-domain non-vacuity
  witnesses (`main_results_sanity_witness`, `thm_threshold_not_computable_sanity_witness`).

## Source correspondence

- `dimension_extractors_6.tex`:
  - Theorem 1.4 (lines 116–118): `Papers.arxiv_1806_05936.thm_vv`.
  - Theorem 1.7 (lines 158–165):
    `Papers.arxiv_1806_05936.thm_main_total`,
    `Papers.arxiv_1806_05936.mem_EXT_iff_characterization`.
  - Theorem 1.10 (lines 311–318):
    `Papers.arxiv_1806_05936.thm_main_partial`,
    `Papers.arxiv_1806_05936.mem_EXTp_iff_characterization`.
  - Theorem 5.1 (lines 1089–1095):
    `Papers.arxiv_1806_05936.thm_vv_improved`,
    `Papers.arxiv_1806_05936.thm_vv_improved_linear`,
    `Papers.arxiv_1806_05936.thm_vv_improved_tight`.
- Adapted from `arXiv:1806.05936v1`.

## Formalization Notes

- Theorem 1.10 (line 314) prints `$k = 1$ and $\alpha \leq \beta$`
  instead of `$k = 1$ and $\beta \leq \alpha$`, contradicting Section 4 (line 888,
  `EXTp(1) = EXT(1)`) and Theorem 1.7 (`(α, β) ∈ EXT(1) ↔ β ≤ α`); certified false as printed in
  both directions by `erratum_thm_main_partial_k_eq_one`.
- Theorem 5.1 (line 1090) prints "a constant $m$" where the quantifier
  body uses the advice length $h$.
-/

public section

namespace Papers.arxiv_1806_05936

open Asymptotics Computability Filter
open scoped Finset

section MainCharacterizations

/-- Complete characterization of total single-source Kolmogorov extractor rates: for `k ≥ 1` and
`α, β ∈ [0, 1]`, `(α, β) ∈ EXT k` if and only if either `k = 1 ∧ β ≤ α`, or `k ≥ 2` and one of
`α = 0 ∧ β = 0`, `α = 1 ∧ β = 1`, or `β < thresholdRatio k α` holds. -/
theorem thm_main_total {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (α, β) ∈ EXT k ↔
      (k = 1 ∧ β ≤ α) ∨
        (2 ≤ k ∧ ((α = 0 ∧ β = 0) ∨ (α = 1 ∧ β = 1) ∨ β < thresholdRatio k α)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · constructor
    · intro hmem
      refine Or.inl ⟨rfl, ?_⟩
      by_contra hlt
      push Not at hlt
      have hgt : thresholdRatio 1 α < β := by simpa [thresholdRatio_one] using hlt
      exact cor_not_ext_of_gt le_rfl hgt hmem
    · rintro (⟨_, hle⟩ | ⟨h2, _⟩)
      · exact ext_of_le le_rfl hα hβ hle
      · omega
  · have hk_ne1 : k ≠ 1 := by omega
    constructor
    · intro hmem
      refine Or.inr ⟨hk2, ?_⟩
      have hle_thr : β ≤ thresholdRatio k α := by
        by_contra hgt
        push Not at hgt
        exact cor_not_ext_of_gt hk hgt hmem
      rcases lt_or_eq_of_le hle_thr with hlt | heq
      · exact Or.inr (Or.inr hlt)
      · rcases eq_or_lt_of_le hα.1 with rfl | hα0
        · rw [thresholdRatio_zero_right] at heq
          exact Or.inl ⟨rfl, heq⟩
        · rcases eq_or_lt_of_le hα.2 with hα_eq1 | hα1
          · subst hα_eq1
            rw [thresholdRatio_one_right hk] at heq
            exact Or.inr (Or.inl ⟨rfl, heq⟩)
          · have hβ_mem := heq ▸ thresholdRatio_mem_Ioo hk hα0 hα1
            by_cases hcomp : cauchyRepReal.IsComputablePoint α
            · have hβ_comp :=
                (computable_iff_computable_thresholdRatio hk2 hα0 hα1 heq).mp hcomp
              exact False.elim
                (thm_neg_tot hk2 hcomp hβ_comp hα0 hα1 hβ_mem.1 hβ_mem.2 heq hmem)
            · exact False.elim
                ((thm_threshold_not_computable hk2 hα0 hα1 heq hcomp).2 hmem)
    · rintro (⟨rfl, _⟩ | ⟨_, hcases⟩)
      · exact absurd rfl hk_ne1
      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hlt
        · exact ext_of_le hk hα hβ le_rfl
        · exact ext_of_le hk hα hβ le_rfl
        · have hα0 : 0 < α := by
            by_contra hle0
            have h0 : α = 0 := le_antisymm (not_lt.mp hle0) hα.1
            rw [h0, thresholdRatio_zero_right] at hlt
            linarith [hβ.1]
          exact cor_ext_of_lt hk2 hα0 hα.2 hβ.1 hβ.2 hlt

/-- Unconditional characterization of `(α, β) ∈ EXT k` without ambient domain binders on `k, α, β`
(recording `α ∈ [0, 1]` and `β ∈ [0, 1]` explicitly on the right-hand side). -/
theorem mem_EXT_iff_characterization {k : ℕ} {α β : ℝ} :
    (α, β) ∈ EXT k ↔
      α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧
        ((k = 1 ∧ β ≤ α) ∨
          (2 ≤ k ∧ ((α = 0 ∧ β = 0) ∨ (α = 1 ∧ β = 1) ∨ β < thresholdRatio k α))) := by
  constructor
  · intro hmem
    have hb := mem_EXT_iff.mp hmem
    exact ⟨hb.2.1, hb.2.2.1, (thm_main_total hb.1 hb.2.1 hb.2.2.1).mp hmem⟩
  · rintro ⟨hα, hβ, hdisj⟩
    have hk : 1 ≤ k := by rcases hdisj with ⟨rfl, _⟩ | ⟨hk2, _⟩ <;> omega
    exact (thm_main_total hk hα hβ).mpr hdisj

/-- Complete characterization of partial single-source Kolmogorov extractor rates: for `k ≥ 1` and
`α, β ∈ [0, 1]`, `(α, β) ∈ EXTp k` if and only if one of the following holds:
1. `k = 1` and `β ≤ α`,
2. `k ≥ 2` and `β < thresholdRatio k α`, or
3. `k ≥ 2`, `β = thresholdRatio k α`, and both `α` and `β` are computable. -/
theorem thm_main_partial {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (α, β) ∈ EXTp k ↔
      (k = 1 ∧ β ≤ α) ∨
        (2 ≤ k ∧ β < thresholdRatio k α) ∨
        (2 ≤ k ∧ β = thresholdRatio k α ∧
          cauchyRepReal.IsComputablePoint α ∧ cauchyRepReal.IsComputablePoint β) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [extp_one_eq_ext_one, thm_main_total le_rfl hα hβ]
    constructor
    · rintro (⟨_, hle⟩ | ⟨h2, _⟩)
      · exact Or.inl ⟨rfl, hle⟩
      · omega
    · rintro (⟨_, hle⟩ | ⟨h2, _⟩ | ⟨h2, _⟩)
      · exact Or.inl ⟨rfl, hle⟩
      · omega
      · omega
  · have hk_ne1 : k ≠ 1 := by omega
    constructor
    · intro hmem
      have hle_thr : β ≤ thresholdRatio k α := by
        by_contra hgt
        push Not at hgt
        exact cor_partial_not_of_gt hk hgt hmem
      rcases lt_or_eq_of_le hle_thr with hlt | heq
      · exact Or.inr (Or.inl ⟨hk2, hlt⟩)
      · refine Or.inr (Or.inr ⟨hk2, heq, ?_⟩)
        rcases eq_or_lt_of_le hα.1 with rfl | hα0
        · rw [thresholdRatio_zero_right] at heq
          subst heq
          have h0 : cauchyRepReal.IsComputablePoint (0 : ℝ) := by
            simpa using isComputablePoint_cauchyRepReal_rat 0
          exact ⟨h0, h0⟩
        · rcases eq_or_lt_of_le hα.2 with hα_eq1 | hα1
          · subst hα_eq1
            rw [thresholdRatio_one_right hk] at heq
            subst heq
            have h1 : cauchyRepReal.IsComputablePoint (1 : ℝ) := by
              simpa using isComputablePoint_cauchyRepReal_rat 1
            exact ⟨h1, h1⟩
          · have hβ_mem := heq ▸ thresholdRatio_mem_Ioo hk hα0 hα1
            have hα_comp :=
              (mem_EXTp_threshold_iff_computable hk2 hα0 hα1 hβ_mem.1 hβ_mem.2 heq).mp hmem
            have hβ_comp :=
              (computable_iff_computable_thresholdRatio hk2 hα0 hα1 heq).mp hα_comp
            exact ⟨hα_comp, hβ_comp⟩
    · rintro (⟨rfl, _⟩ | ⟨_, hlt⟩ | ⟨_, heq, hα_comp, hβ_comp⟩)
      · exact absurd rfl hk_ne1
      · have hα0 : 0 < α := by
          by_contra hle0
          have h0 : α = 0 := le_antisymm (not_lt.mp hle0) hα.1
          rw [h0, thresholdRatio_zero_right] at hlt
          linarith [hβ.1]
        exact EXT_subset_EXTp k (cor_ext_of_lt hk2 hα0 hα.2 hβ.1 hβ.2 hlt)
      · rcases eq_or_lt_of_le hα.1 with rfl | hα0
        · rw [thresholdRatio_zero_right] at heq
          subst heq
          exact EXT_subset_EXTp k (ext_of_le hk hα hβ le_rfl)
        · rcases eq_or_lt_of_le hα.2 with hα_eq1 | hα1
          · subst hα_eq1
            rw [thresholdRatio_one_right hk] at heq
            subst heq
            exact EXT_subset_EXTp k (ext_of_le hk hα hβ le_rfl)
          · have hβ_mem := heq ▸ thresholdRatio_mem_Ioo hk hα0 hα1
            exact mem_EXTp_of_threshold_computable hk hα0 hα1 hβ_mem.1 hβ_mem.2 hα_comp hβ_comp heq

/-- Unconditional characterization of `(α, β) ∈ EXTp k` without ambient domain binders on
`k, α, β`. -/
theorem mem_EXTp_iff_characterization {k : ℕ} {α β : ℝ} :
    (α, β) ∈ EXTp k ↔
      α ∈ Set.Icc (0 : ℝ) 1 ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧
        ((k = 1 ∧ β ≤ α) ∨
          (2 ≤ k ∧ β < thresholdRatio k α) ∨
          (2 ≤ k ∧ β = thresholdRatio k α ∧
            cauchyRepReal.IsComputablePoint α ∧ cauchyRepReal.IsComputablePoint β)) := by
  constructor
  · intro hmem
    have hb := mem_EXTp_iff.mp hmem
    exact ⟨hb.2.1, hb.2.2.1, (thm_main_partial hb.1 hb.2.1 hb.2.2.1).mp hmem⟩
  · rintro ⟨hα, hβ, hdisj⟩
    have hk : 1 ≤ k := by
      rcases hdisj with ⟨rfl, _⟩ | ⟨hk2, _⟩ | ⟨hk2, _⟩ <;> omega
    exact (thm_main_partial hk hα hβ).mpr hdisj

/-- Counterexample at `k = 1` certifying `(0, 1) ∉ EXTp 1` (despite `0 ≤ 1`) and
`(1, 0) ∈ EXTp 1` (despite `¬(1 ≤ 0)`). -/
theorem erratum_thm_main_partial_k_eq_one :
    ((0 : ℝ), (1 : ℝ)) ∉ EXTp 1 ∧ ((1 : ℝ), (0 : ℝ)) ∈ EXTp 1 := by
  rw [extp_one_eq_ext_one]
  refine ⟨?_, ext_of_le le_rfl ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)⟩
  exact cor_not_ext_of_gt le_rfl (by simp)

/-- Counterexample showing `0 < β` is necessary in `prop_controlling_f`: at `k = 2`, `α = 1 / 2`,
`β = 0`, `f n = 2 ^ n` and `d = 1` satisfy `HasHypergraphWitnessC 2 (1 / 2) 0 (fun n ↦ 2 ^ n) 1`
(since any `U` with `#U ≤ 2 ^ (0 * n) = 1` spans `0` edges in a `2`-uniform hypergraph), while
`f(n) ≤ ((1 - β) / (1 - α)) * k * n + C₂` fails for every `C₂`. -/
theorem erratum_prop_controlling_f_beta_zero :
    HasHypergraphWitnessC 2 (1 / 2) 0 (fun n ↦ 2 ^ n) 1 ∧
      ¬∃ C₂ : ℝ, ∀ n : ℕ,
        ((2 ^ n : ℕ) : ℝ) ≤ ((1 - (0 : ℝ)) / (1 - (1 / 2 : ℝ))) * (2 : ℝ) * (n : ℝ) + C₂ := by
  refine ⟨?_, ?_⟩
  · rw [HasHypergraphWitnessC_def]
    refine ⟨primrec_pow.to_comp.comp (Computable.const 2) Computable.id,
      Nat.pow_right_injective (by norm_num), ⟨0, fun n ↦ by simp⟩, fun n hkn ↦ ?_⟩
    have h0_lt : 0 < 2 ^ n := by omega
    have h1_lt : 1 < 2 ^ n := by omega
    let e₀ : Finset (Fin (2 ^ n)) := {⟨0, h0_lt⟩, ⟨1, h1_lt⟩}
    have he₀_card : #e₀ = 2 := by
      rw [Finset.card_pair]
      intro h
      exact absurd (congrArg Fin.val h) Nat.zero_ne_one
    let G : MultiHypergraph (Fin (2 ^ n)) (Fin (2 ^ (2 ^ n))) :=
      { verts := Finset.univ
        edges := Finset.univ
        inc := fun _ ↦ e₀
        inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
        inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) }
    have hu : G.IsUniform 2 := fun _ _ ↦ he₀_card
    refine ⟨Fin (2 ^ (2 ^ n)), G, rfl, hu, by simp [G], fun U hU_le ↦ ?_⟩
    have hU1 : #U ≤ 1 := by
      have hR : (#U : ℝ) ≤ 1 := by simpa using hU_le
      exact_mod_cast hR
    rw [edgeCount_eq_zero_of_isUniform_of_card_lt hu (by omega), Nat.cast_zero]
    positivity
  · rintro ⟨C₂, hC₂⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (|C₂| + 16)
    have hm5 : 5 ≤ m := by
      have : (5 : ℝ) < (m : ℝ) := by linarith [abs_nonneg C₂]
      exact_mod_cast this.le
    have hpow : 5 * m ≤ 2 ^ m := by
      clear hm hC₂ C₂
      induction m, hm5 using Nat.le_induction with
      | base => norm_num
      | succ n hn5 ih =>
        rw [pow_succ]
        omega
    have hpowR : 5 * (m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hpow
    have hb := hC₂ m
    have hrhs : ((1 - (0 : ℝ)) / (1 - (1 / 2 : ℝ))) * (2 : ℝ) * (m : ℝ) = 4 * (m : ℝ) := by
      norm_num
    rw [hrhs] at hb
    linarith [le_abs_self C₂]

end MainCharacterizations

section ConstantAdviceTheorems

private lemma exists_large_n_and_fn_of_injective {f : ℕ → ℕ} (hinj : Function.Injective f)
    (N M : ℕ) : ∃ n ≥ N, M ≤ f n := by
  classical
  let S : Finset ℕ := Finset.range N ∪ (Finset.range M).biUnion fun y ↦
    if h : ∃ x, f x = y then {Classical.choose h} else ∅
  obtain ⟨n, hn⟩ := Finset.exists_notMem S
  have hnN : N ≤ n := by
    by_contra hlt
    exact hn (Finset.mem_union_left _ (Finset.mem_range.mpr (not_le.mp hlt)))
  have hfnM : M ≤ f n := by
    by_contra hlt
    have hy : f n ∈ Finset.range M := Finset.mem_range.mpr (not_le.mp hlt)
    have hex : ∃ x, f x = f n := ⟨n, rfl⟩
    have hch : Classical.choose hex = n := hinj (Classical.choose_spec hex)
    have hmem : n ∈ (Finset.range M).biUnion fun y ↦
        if h : ∃ x, f x = y then {Classical.choose h} else ∅ := by
      refine Finset.mem_biUnion.mpr ⟨f n, hy, ?_⟩
      simp [hex, hch]
    exact hn (Finset.mem_union_right _ hmem)
  exact ⟨n, hnN, hfnM⟩

private lemma partrec₂_filter_output_length {f : ℕ → ℕ} (hf : Computable f)
    (hinj : Function.Injective f) {E : List Bool → List Bool →. List Bool} (hE : Partrec₂ E) :
    ∃ E' : List Bool → List Bool →. List Bool,
      Partrec₂ E' ∧
      (∀ (n : ℕ) (σ a τ : List Bool), σ.length = f n → τ ∈ E' σ a →
        τ ∈ E σ a ∧ τ.length = n) ∧
      (∀ (n : ℕ) (σ a τ : List Bool), σ.length = f n → τ ∈ E σ a → τ.length = n →
        τ ∈ E' σ a) := by
  let invF : List Bool →. ℕ := fun σ ↦ Nat.rfind ↑(fun n : ℕ ↦ decide (f n = σ.length))
  have hinv_part : Partrec invF := by
    have hp : Primrec (fun x : List Bool × ℕ ↦ x.1.length) :=
      Primrec.list_length.comp Primrec.fst
    have hq : Computable₂ (fun (σ : List Bool) (n : ℕ) ↦ decide (f n = σ.length)) :=
      (Primrec.eq.decide.to_comp.comp (hf.comp Computable.snd) hp.to_comp).to₂
    exact Partrec.rfind hq.partrec₂
  have hinv_eq : ∀ (n : ℕ) (σ : List Bool), σ.length = f n → invF σ = Part.some n := by
    intro n σ hlen
    refine Part.ext fun m ↦ ?_
    dsimp only [invF]
    rw [Nat.mem_rfind]
    change (true ∈ Part.some (decide (f m = σ.length)) ∧
      ∀ {j : ℕ}, j < m → false ∈ Part.some (decide (f j = σ.length))) ↔
        m ∈ Part.some n
    simp only [Part.mem_some_iff]
    constructor
    · rintro ⟨h1, _⟩
      exact hinj ((of_decide_eq_true h1.symm).trans hlen)
    · rintro rfl
      refine ⟨(decide_eq_true hlen.symm).symm, fun {j} hj ↦ ?_⟩
      exact (Bool.eq_false_iff.mpr (decide_eq_true_iff.not.mpr fun hfj ↦
        hj.ne (hinj (hfj.trans hlen)))).symm
  let E' : List Bool → List Bool →. List Bool := fun σ a ↦
    (invF σ).bind fun n ↦ (E σ a).bind fun τ ↦
      if τ.length = n then Part.some τ else Part.none
  have hE'_part : Partrec₂ E' := by
    have h1 : Partrec (fun p : List Bool × List Bool ↦ invF p.1) :=
      hinv_part.comp Computable.fst
    have hbranch : Partrec₂ (fun (p : List Bool × List Bool) (n : ℕ) ↦
        (E p.1 p.2).bind fun τ ↦ if τ.length = n then Part.some τ else Part.none) := by
      have hev : Partrec (fun q : (List Bool × List Bool) × ℕ ↦ E q.1.1 q.1.2) :=
        Partrec₂.comp hE (Computable.fst.comp Computable.fst)
          (Computable.snd.comp Computable.fst)
      have hchk : Partrec (fun r : ((List Bool × List Bool) × ℕ) × List Bool ↦
          if r.2.length = r.1.2 then Part.some r.2 else Part.none) := by
        have hc : Computable (fun r : ((List Bool × List Bool) × ℕ) × List Bool ↦
            decide (r.2.length = r.1.2)) :=
          Primrec.eq.decide.to_comp.comp
            (Primrec.list_length.to_comp.comp Computable.snd)
            (Computable.snd.comp Computable.fst)
        exact (Partrec.cond hc (Partrec.some.comp Computable.snd) Partrec.none).of_eq
          fun r ↦ by by_cases h : r.2.length = r.1.2 <;> simp [h]
      exact (Partrec.bind hev hchk.to₂).to₂
    exact (Partrec.bind h1 hbranch).to₂
  refine ⟨E', hE'_part, fun n σ a τ hlen hmem ↦ ?_, fun n σ a τ hlen hmem hτlen ↦ ?_⟩
  · dsimp only [E'] at hmem
    rw [hinv_eq n σ hlen, Part.mem_bind_iff] at hmem
    obtain ⟨m, hm, hmem2⟩ := hmem
    rw [Part.mem_some_iff] at hm
    rcases hm with rfl
    rw [Part.mem_bind_iff] at hmem2
    obtain ⟨τ', hτ', hif⟩ := hmem2
    by_cases heq : τ'.length = m
    · simp only [heq, ↓reduceIte, Part.mem_some_iff] at hif
      subst hif
      exact ⟨hτ', heq⟩
    · simp [heq] at hif
  · dsimp only [E']
    rw [hinv_eq n σ hlen, Part.mem_bind_iff]
    exact ⟨n, Part.mem_some n, Part.mem_bind_iff.mpr ⟨τ, hmem, by simp [hτlen]⟩⟩

/-- Tight constant-advice extraction rate upper bound: for `α ∈ (0, 1)`, any `β : ℝ`, advice length
`h : ℕ`, computable injective `f : ℕ → ℕ`, partial computable `E`, and additive slack `d : ℕ` (in
particular `d = 0`), if every input `σ` of length `f n` with `C(σ) ≥ α |σ| + d` admits an `h`-bit
advice `a` and output `τ ∈ E σ a` of length `n` with `C(τ) ≥ β |τ| - d`, then
`β ≤ thresholdRatio (2 ^ h) α` and hence
`β ≤ 1 - ((1 - α) / α) * 2 ^ (-h) + ((1 - α) / α) ^ 2 * 2 ^ (-2 * h)` (where the error term is
`o(2 ^ (-h))` by `thresholdRatio_two_pow_isLittleO`). -/
theorem thm_vv_improved {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {h : ℕ}
    {f : ℕ → ℕ} (hf : Computable f) (hinj : Function.Injective f)
    {E : List Bool → List Bool →. List Bool} (hE : Partrec₂ E) {d : ℕ}
    (hspec : ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
      α * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
        ∃ (a τ : List Bool), a.length = h ∧ τ ∈ E σ a ∧ τ.length = n ∧
          β * (τ.length : ℝ) - (d : ℝ) ≤ (plainComplexity τ : ℝ)) :
    β ≤ thresholdRatio (2 ^ h) α ∧
      β ≤ 1 - ((1 - α) / α) * (2 : ℝ) ^ (-(h : ℤ)) +
        ((1 - α) / α) ^ 2 * (2 : ℝ) ^ (-2 * (h : ℤ)) := by
  have hk1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by norm_num)
  have hthr_mem := thresholdRatio_mem_Ioo hk1 hα0 hα1
  have hle_thr : β ≤ thresholdRatio (2 ^ h) α := by
    by_cases hβ0 : β ≤ 0
    · linarith [hthr_mem.1]
    push Not at hβ0
    by_cases hβ1 : 1 < β
    · exfalso
      obtain ⟨c_len, hc_len⟩ := plainComplexity_le_length
      obtain ⟨N, hN⟩ := exists_nat_gt (((d : ℝ) + (c_len : ℝ) + 1) / (β - 1))
      obtain ⟨M, hM⟩ := exists_nat_gt ((d : ℝ) / (1 - α))
      obtain ⟨n, hnN, hfnM⟩ := exists_large_n_and_fn_of_injective hinj N M
      obtain ⟨σ, hσ_len, hσ_C⟩ := exists_length_eq_and_le_plainComplexity (f n)
      have hC_ge : α * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) := by
        rw [hσ_len]
        have hM_lt : (d : ℝ) / (1 - α) < (f n : ℝ) :=
          hM.trans_le (by exact_mod_cast hfnM)
        have hmul := (div_lt_iff₀ (sub_pos.mpr hα1)).mp hM_lt
        have hσR : (f n : ℝ) ≤ (plainComplexity σ : ℝ) := by exact_mod_cast hσ_C
        linarith
      obtain ⟨_, τ, _, _, hτ_len, hτ_C⟩ := hspec n σ hσ_len hC_ge
      have hτ_ub : (plainComplexity τ : ℝ) ≤ (n : ℝ) + (c_len : ℝ) := by
        simpa [hτ_len] using (by exact_mod_cast hc_len τ :
          (plainComplexity τ : ℝ) ≤ (τ.length : ℝ) + (c_len : ℝ))
      rw [hτ_len] at hτ_C
      have hN_lt : ((d : ℝ) + (c_len : ℝ) + 1) / (β - 1) < (n : ℝ) :=
        hN.trans_le (by exact_mod_cast hnN)
      have hmul := (div_lt_iff₀ (sub_pos.mpr hβ1)).mp hN_lt
      linarith
    push Not at hβ1
    obtain ⟨E', hE'_part, hE'_sub, hE'_mem⟩ := partrec₂_filter_output_length hf hinj hE
    obtain ⟨Γ, hΓ_part, hΓ_def, hΓ_adv⟩ := advice_to_partrec_family hE'_part h
    have hmem_extp : (α, β) ∈ EXTp (2 ^ h) := by
      rw [mem_EXTp_iff]
      refine ⟨hk1, ⟨hα0.le, hα1.le⟩, ⟨hβ0.le, hβ1⟩, f, Γ, d, hf, hinj, hΓ_part,
        fun n σ hlen ↦ ⟨fun i τ hτ ↦ ?_, fun hC ↦ ?_⟩⟩
      · rw [hΓ_def] at hτ
        exact (hE'_sub n σ (padBits h i.1) τ hlen hτ).2
      · obtain ⟨a, τ, halen, hτE, hτlen, hτC⟩ := hspec n σ hlen hC
        obtain ⟨i, hi_eq⟩ := hΓ_adv σ a halen
        refine ⟨i, τ, ?_, hτC⟩
        rw [hi_eq]
        exact hE'_mem n σ a τ hlen hτE hτlen
    by_contra hgt
    push Not at hgt
    exact cor_partial_not_of_gt hk1 hgt hmem_extp
  exact ⟨hle_thr, hle_thr.trans (thresholdRatio_two_pow_bounds h hα0 hα1.le).2⟩

/-- Specialization of `thm_vv_improved` to a linear input-length function `f n = c * n + b`
(`1 ≤ c`) and `d = 0`. -/
theorem thm_vv_improved_linear {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {h c b : ℕ} (hc : 1 ≤ c)
    {E : List Bool → List Bool →. List Bool} (hE : Partrec₂ E)
    (hspec : ∀ (n : ℕ) (σ : List Bool), σ.length = c * n + b →
      α * (σ.length : ℝ) ≤ (plainComplexity σ : ℝ) →
        ∃ (a τ : List Bool), a.length = h ∧ τ ∈ E σ a ∧ τ.length = n ∧
          β * (τ.length : ℝ) ≤ (plainComplexity τ : ℝ)) :
    β ≤ thresholdRatio (2 ^ h) α ∧
      β ≤ 1 - ((1 - α) / α) * (2 : ℝ) ^ (-(h : ℤ)) +
        ((1 - α) / α) ^ 2 * (2 : ℝ) ^ (-2 * (h : ℤ)) := by
  have hf : Computable (fun n : ℕ ↦ c * n + b) :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const c) Primrec.id)
      (Primrec.const b)).to_comp
  have hinj : Function.Injective (fun n : ℕ ↦ c * n + b) := by
    intro n₁ n₂ heq
    dsimp only at heq
    have hmul : c * n₁ = c * n₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  refine thm_vv_improved hα0 hα1 hf hinj hE (d := 0) fun n σ hlen hC ↦ ?_
  simp only [Nat.cast_zero, add_zero, sub_zero] at hC ⊢
  exact hspec n σ hlen hC

/-- Matching achievability for `h`-bit constant advice: for every `h : ℕ`, `α ∈ (0, 1)`, and
`β ∈ [0, thresholdRatio (2 ^ h) α)`, there exist a total computable binary extractor `E`, a
computable injective function `f : ℕ → ℕ`, and `d : ℕ` extracting rate `β` from rate `α` using `h`
bits of advice. -/
theorem thm_vv_improved_tight (h : ℕ) {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hlt : β < thresholdRatio (2 ^ h) α) :
    ∃ (E : List Bool → List Bool → List Bool) (f : ℕ → ℕ) (d : ℕ),
      Computable₂ E ∧ Computable f ∧ Function.Injective f ∧
      ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
        (∀ a : List Bool, a.length = h → (E σ a).length = n) ∧
        (α * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
          ∃ a : List Bool, a.length = h ∧
            β * ((E σ a).length : ℝ) - (d : ℝ) ≤ (plainComplexity (E σ a) : ℝ)) := by
  have hk1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by norm_num)
  have hβ1 : β ≤ 1 := hlt.le.trans (thresholdRatio_mem_Ioo hk1 hα0 hα1).2.le
  have hext := cor_ext_of_lt_of_one_le hk1 hα0 hα1.le hβ0 hβ1 hlt
  rw [mem_EXT_iff] at hext
  obtain ⟨_, _, _, f, Γ, d, hf, hinj, hΓ, hspec⟩ := hext
  obtain ⟨E, hE_comp, hE_pad, hE_adv⟩ := total_family_to_advice h hΓ
  refine ⟨E, f, d, hE_comp, hf, hinj, fun n σ hlen ↦ ⟨fun a ha ↦ ?_, fun hC ↦ ?_⟩⟩
  · obtain ⟨i, hi⟩ := hE_adv σ a ha
    rw [hi]
    exact (hspec n σ hlen).1 i
  · obtain ⟨i, hiC⟩ := (hspec n σ hlen).2 hC
    refine ⟨padBits h i.1, by simp, ?_⟩
    rw [hE_pad i σ]
    exact hiC

/-- Vereshchagin–Vyugin / Zimand constant-advice rate upper bound: under the hypotheses of
`thm_vv_improved`, `β ≤ 1 - (1 - α) / (2 ^ (h + 1) - 1)` (holding unconditionally for every
`h : ℕ`, strictly refined for `h ≥ 1` by `thm_vv_improved` via `thresholdRatio_two_pow_lt_vv`). -/
theorem thm_vv {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {h : ℕ}
    {f : ℕ → ℕ} (hf : Computable f) (hinj : Function.Injective f)
    {E : List Bool → List Bool →. List Bool} (hE : Partrec₂ E) {d : ℕ}
    (hspec : ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
      α * (σ.length : ℝ) + (d : ℝ) ≤ (plainComplexity σ : ℝ) →
        ∃ (a τ : List Bool), a.length = h ∧ τ ∈ E σ a ∧ τ.length = n ∧
          β * (τ.length : ℝ) - (d : ℝ) ≤ (plainComplexity τ : ℝ)) :
    β ≤ 1 - (1 - α) / ((2 : ℝ) ^ (h + 1) - 1) :=
  (thm_vv_improved hα0 hα1 hf hinj hE hspec).1.trans
    (thresholdRatio_two_pow_le_vv h ⟨hα0.le, hα1.le⟩)

end ConstantAdviceTheorems

section SanityWitnesses

/-- Non-vacuity witness for `thm_threshold_not_computable`: constructs an explicit non-computable
real `α ∈ (0, 1)` and `β = thresholdRatio 2 α ∈ (0, 1)` satisfying `(α, β) ∉ EXTp 2` and
`(α, β) ∉ EXT 2`. -/
theorem thm_threshold_not_computable_sanity_witness :
    ∃ α β : ℝ,
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
      β = thresholdRatio 2 α ∧
      ¬cauchyRepReal.IsComputablePoint α ∧
      ¬cauchyRepReal.IsComputablePoint β ∧
      (α, β) ∉ EXTp 2 ∧ (α, β) ∉ EXT 2 := by
  obtain ⟨x, hx⟩ := exists_not_isComputablePoint_cauchyRepReal
  let m : ℤ := Int.floor x
  let α : ℝ := x - (m : ℝ)
  have hα_nn : 0 ≤ α := sub_nonneg.mpr (Int.floor_le x)
  have hα1 : α < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  have hα_not : ¬cauchyRepReal.IsComputablePoint α := by
    intro hcomp
    have hm_comp : (m : ℝ) ∈ computableRealSubring := by
      rw [mem_computableRealSubring_iff]
      simpa using isComputablePoint_cauchyRepReal_rat (m : ℚ)
    have hx_eq : x = α + (m : ℝ) := by dsimp [α]; ring
    rw [hx_eq] at hx
    exact hx (mem_computableRealSubring_iff.mp
      (computableRealSubring.add_mem (mem_computableRealSubring_iff.mpr hcomp) hm_comp))
  have hα0 : 0 < α := by
    rcases eq_or_lt_of_le hα_nn with h0 | hpos
    · exfalso
      apply hα_not
      rw [← h0]
      simpa using isComputablePoint_cauchyRepReal_rat 0
    · exact hpos
  let β : ℝ := thresholdRatio 2 α
  have hβ_mem := thresholdRatio_mem_Ioo (by omega : 1 ≤ 2) hα0 hα1
  have hβ_not : ¬cauchyRepReal.IsComputablePoint β :=
    fun hβc ↦ hα_not ((computable_iff_computable_thresholdRatio le_rfl hα0 hα1 rfl).mpr hβc)
  have hnot := thm_threshold_not_computable le_rfl hα0 hα1 rfl hα_not
  exact ⟨α, β, hα0, hα1, hβ_mem.1, hβ_mem.2, rfl, hα_not, hβ_not, hnot.1, hnot.2⟩

/-- Joint intended-domain non-vacuity witness across `thm_main_total` (`EXT 2`) and
`thm_main_partial` (`EXTp 2`) at `α = 1 / 2` (critical threshold
`thresholdRatio 2 (1 / 2) = 2 / 3`), simultaneously certifying strict separation
`EXT 2 ⊂ EXTp 2` at `(1 / 2, 2 / 3)`. -/
theorem main_results_sanity_witness :
    ((1 / 2 : ℝ), (3 / 5 : ℝ)) ∈ EXT 2 ∧
      ((1 / 2 : ℝ), (2 / 3 : ℝ)) ∉ EXT 2 ∧
      ((1 / 2 : ℝ), (2 / 3 : ℝ)) ∈ EXTp 2 ∧
      ((1 / 2 : ℝ), (3 / 4 : ℝ)) ∉ EXTp 2 := by
  have hcomp_half : cauchyRepReal.IsComputablePoint (1 / 2 : ℝ) := by
    simpa using isComputablePoint_cauchyRepReal_rat (1 / 2 : ℚ)
  have hcomp_23 : cauchyRepReal.IsComputablePoint (2 / 3 : ℝ) := by
    simpa using isComputablePoint_cauchyRepReal_rat (2 / 3 : ℚ)
  have hthr : thresholdRatio 2 (1 / 2) = 2 / 3 := by
    rw [thresholdRatio_def]; norm_num
  have h1 : ((1 / 2 : ℝ), (3 / 5 : ℝ)) ∈ EXT 2 :=
    (thm_main_total (by omega) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mpr
      (Or.inr ⟨le_rfl, Or.inr (Or.inr (by rw [hthr]; norm_num))⟩)
  have h2 : ((1 / 2 : ℝ), (2 / 3 : ℝ)) ∉ EXT 2 := by
    rw [thm_main_total (by omega) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩, hthr]
    norm_num
  have h3 : ((1 / 2 : ℝ), (2 / 3 : ℝ)) ∈ EXTp 2 :=
    (thm_main_partial (by omega) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mpr
      (Or.inr (Or.inr ⟨le_rfl, hthr.symm, hcomp_half, hcomp_23⟩))
  have h4 : ((1 / 2 : ℝ), (3 / 4 : ℝ)) ∉ EXTp 2 :=
    cor_partial_not le_rfl (by rw [hthr]; norm_num)
  exact ⟨h1, h2, h3, h4⟩

end SanityWitnesses

end Papers.arxiv_1806_05936

end
