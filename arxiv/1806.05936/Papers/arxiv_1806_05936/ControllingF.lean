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

public import Papers.arxiv_1806_05936.HypergraphCorrespondence
public import Papers.arxiv_1806_05936.RareEventsBipartite
public import Papers.arxiv_1806_05936.UnboundedAdviceGraph

import PaperLib.Computability.ComputableAnalysis.CauchyReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic.Positivity
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.FiniteSet

/-!
# Controlling `f(n)` and Impossibility above the Threshold Curve

This module formalizes Proposition 3.9 (`prop:controlling-f`) and Corollary 3.10 of
`arXiv:1806.05936v2` (Section 3.3, lines 641–670):

- Any hypergraph witness `HasHypergraphWitnessC k α β f d` (`k ≥ 2`, `α < 1`, `0 < β`)
  satisfies the two-sided linear bound
  `(β / α) * n - O(1) ≤ f(n) ≤ ((1 - β) / (1 - α)) * k * n + O(1)`.
- Whenever `β > thresholdRatio k α` (`k ≥ 1`), `(α, β) ∉ EXT k`.

## Main declarations

- `Papers.arxiv_1806_05936.prop_controlling_f`: Proposition 3.9 (`prop:controlling-f`), proving
  `(β / α) * n - O(1) ≤ f(n) ≤ k * n * (1 - β) / (1 - α) + O(1)` via Lemma 3.4
  (`lem_subset_edgeCount`).
- `Papers.arxiv_1806_05936.cor_not_ext_of_gt`: Corollary 3.10, `(α, β) ∉ EXT k` whenever
  `β > thresholdRatio k α` (`k ≥ 1`).

## Source correspondence

- `dimension_extractors_6.tex` (`arXiv:1806.05936v2`, Section 3.3):
  - Proposition 3.9 (lines 641–659):
    `Papers.arxiv_1806_05936.prop_controlling_f`.
  - Corollary 3.10 (lines 663–670): `Papers.arxiv_1806_05936.cor_not_ext_of_gt`.
- Adapted from `arXiv:1806.05936v2`.

## Formalization Notes

- Proposition 3.9 (lines 641–645) divides by `1 - α` (line 656) and applies Lemma 3.4 to a subset
  `U` of size `⌊2 ^ (β * n)⌋ ≥ c_k` (line 650), which requires `α < 1` and `0 < β`
  (cf. Section 3.3, line 637, and Theorem 3.5, line 427; for `β ≥ 1` with
  `α < 1`, `HasHypergraphWitnessC k α β f d` is itself unsatisfiable).
-/

public section

namespace Papers.arxiv_1806_05936

open Computability Filter
open scoped BigOperators Finset Nat

section ControllingF

/-- Two-sided linear sandwich for hypergraph extractor witnesses: for `k ≥ 2`, `α < 1`, `0 < β`,
and any witness `(f, d)` satisfying `HasHypergraphWitnessC k α β f d`, there exist constants
`C₁, C₂ : ℝ` such that `(β / α) * n - C₁ ≤ f(n) ≤ ((1 - β) / (1 - α)) * k * n + C₂` for all
`n : ℕ`. -/
theorem prop_controlling_f {k : ℕ} (hk : 2 ≤ k) {α β : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β)
    {f : ℕ → ℕ} {d : ℕ} (hC : HasHypergraphWitnessC k α β f d) :
    (∃ C₁ : ℝ, ∀ n : ℕ, (β / α) * (n : ℝ) - C₁ ≤ (f n : ℝ)) ∧
    (∃ C₂ : ℝ, ∀ n : ℕ, (f n : ℝ) ≤ ((1 - β) / (1 - α)) * (k : ℝ) * (n : ℝ) + C₂) := by
  classical
  by_cases hβ1 : β < 1
  swap
  · push Not at hβ1
    exfalso
    rw [HasHypergraphWitnessC_def] at hC
    rcases hC with ⟨_, hinj, _, hG⟩
    have h1sub : 0 < 1 - α := sub_pos.mpr hα1
    obtain ⟨M, hM⟩ := exists_nat_gt ((d : ℝ) / (1 - α))
    obtain ⟨n, hn_ge, hfn_ge⟩ := exists_ge_of_injective hinj k M
    have hkn : k ≤ 2 ^ n := hn_ge.trans Nat.lt_two_pow_self.le
    obtain ⟨E, G, _, _, he, hU_upper⟩ := hG n hkn
    have huniv_le : (#(Finset.univ : Finset (Fin (2 ^ n))) : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := by
      rw [Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (le_mul_of_one_le_left (Nat.cast_nonneg n) hβ1)
    have hed_lt := hU_upper Finset.univ huniv_le
    rw [edgeCount_univ, he, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hed_lt
    have hexp_lt : (f n : ℝ) < α * (f n : ℝ) + (d : ℝ) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hed_lt
    have hfn_lt : (f n : ℝ) < (M : ℝ) :=
      ((lt_div_iff₀ h1sub).mpr (by linarith)).trans hM
    exact not_lt_of_ge (by exact_mod_cast hfn_ge) hfn_lt
  rw [HasHypergraphWitnessC_def] at hC
  rcases hC with ⟨_, _, hlb, hG⟩
  refine ⟨hlb, ?_⟩
  obtain ⟨c_k, hkc, hc_k⟩ := lem_subset_edgeCount hk
  have hev : ∀ᶠ n : ℕ in atTop,
      k ≤ 2 ^ n ∧
      (c_k : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) - 1 ∧
      (2 : ℝ) ^ (β * (n : ℝ)) ≤ (2 : ℝ) ^ (n : ℝ) := by
    have h1 : ∀ᶠ n : ℕ in atTop, k ≤ 2 ^ n :=
      (eventually_ge_atTop k).mono fun n hn ↦ hn.trans Nat.lt_two_pow_self.le
    have h2 : ∀ᶠ n : ℕ in atTop, (c_k : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) - 1 := by
      have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (β * (n : ℝ))) atTop atTop :=
        (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hβ0)
      exact (ht.eventually (eventually_ge_atTop ((c_k : ℝ) + 1))).mono fun n hn ↦ by linarith
    have h3 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (β * (n : ℝ)) ≤ (2 : ℝ) ^ (n : ℝ) :=
      Eventually.of_forall fun n ↦
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_of_le_one_left (Nat.cast_nonneg n) hβ1.le)
    exact h1.and (h2.and h3)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let M₀ : ℕ := ∑ m ∈ Finset.range N₀, f m
  let C_large : ℝ := ((d : ℝ) + (k : ℝ) + 1) / (1 - α)
  refine ⟨max (M₀ : ℝ) C_large, fun n ↦ ?_⟩
  have hslope_nn : 0 ≤ ((1 - β) / (1 - α)) * (k : ℝ) * (n : ℝ) := by
    have : 0 < 1 - α := sub_pos.mpr hα1
    have : 0 < 1 - β := sub_pos.mpr hβ1
    positivity
  by_cases hn_lt : n < N₀
  · have hfn_le : f n ≤ M₀ :=
      Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn_lt)
    have hM_le : (M₀ : ℝ) ≤ max (M₀ : ℝ) C_large := le_max_left _ _
    have hfn_R : (f n : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hfn_le
    linarith
  · push Not at hn_lt
    obtain ⟨hkn, hck_le, hβn_le_n⟩ := hN₀ n hn_lt
    obtain ⟨E, G, hv, hu, he, hU_upper⟩ := hG n hkn
    let u : ℕ := Nat.floor ((2 : ℝ) ^ (β * (n : ℝ)))
    have hu_le_pow : (u : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := Nat.floor_le (by positivity)
    have hu_gt : (2 : ℝ) ^ (β * (n : ℝ)) - 1 < (u : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ (β * (n : ℝ)))
      change (2 : ℝ) ^ (β * (n : ℝ)) < (u : ℝ) + 1 at hlt
      linarith
    have hcu : c_k ≤ u := by exact_mod_cast (hck_le.trans hu_gt.le)
    have hverts_card : #G.verts = 2 ^ n := by simp [hv]
    have hun : u ≤ #G.verts := by
      rw [hverts_card]
      have hle_R : (u : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact hu_le_pow.trans hβn_le_n
      exact_mod_cast hle_R
    have hu_ge_half : (2 : ℝ) ^ (β * (n : ℝ) - 1) ≤ (u : ℝ) := by
      have hck2 : (2 : ℝ) ≤ (c_k : ℝ) := by exact_mod_cast (hk.trans hkc)
      have hsplit : (2 : ℝ) ^ (β * (n : ℝ)) = 2 * (2 : ℝ) ^ (β * (n : ℝ) - 1) := by
        conv_lhs => rw [show β * (n : ℝ) = (β * (n : ℝ) - 1) + 1 by ring]
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        ring
      linarith
    obtain ⟨U, _, hU_card, hU_lower⟩ := hc_k G hu hcu hun
    have hU_lt : (edgeCount G U : ℝ) < (2 : ℝ) ^ (α * (f n : ℝ) + (d : ℝ)) :=
      hU_upper U (hU_card.symm ▸ hu_le_pow)
    have hpseudo : pseudoDensity G k = (2 : ℝ) ^ ((f n : ℝ) - (k : ℝ) * (n : ℝ)) := by
      rw [pseudoDensity_def, he, hverts_card]
      have hnum : ((2 ^ f n : ℕ) : ℝ) = (2 : ℝ) ^ (f n : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      have hden : ((2 ^ n : ℕ) : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * (n : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast]
        push_cast; ring_nf
      rw [hnum, hden, ← Real.rpow_sub (by norm_num)]
    have hu_pow_ge : (2 : ℝ) ^ ((k : ℝ) * β * (n : ℝ) - (k : ℝ)) ≤ (u : ℝ) ^ k := by
      have h1 : ((2 : ℝ) ^ (β * (n : ℝ) - 1)) ^ k ≤ (u : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) hu_ge_half k
      have h2 : ((2 : ℝ) ^ (β * (n : ℝ) - 1)) ^ k =
          (2 : ℝ) ^ ((k : ℝ) * β * (n : ℝ) - (k : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (β * (n : ℝ) - 1)) k, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rwa [h2] at h1
    have hlower_pow :
        (2 : ℝ) ^ ((f n : ℝ) - (k : ℝ) * (n : ℝ) + (k : ℝ) * β * (n : ℝ) - (k : ℝ) - 1) ≤
          (edgeCount G U : ℝ) := by
      have h99 : (1 / 2 : ℝ) ≤ 99 / 100 := by norm_num
      have hstep :
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((f n : ℝ) - (k : ℝ) * (n : ℝ)) *
              (2 : ℝ) ^ ((k : ℝ) * β * (n : ℝ) - (k : ℝ)) ≤
            (99 / 100 : ℝ) * pseudoDensity G k * (u : ℝ) ^ k := by
        rw [hpseudo]
        have hm1 : (1 / 2 : ℝ) * (2 : ℝ) ^ ((f n : ℝ) - (k : ℝ) * (n : ℝ)) ≤
            (99 / 100 : ℝ) * (2 : ℝ) ^ ((f n : ℝ) - (k : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h99 (by positivity)
        exact mul_le_mul hm1 hu_pow_ge (by positivity) (by positivity)
      have heq_pow :
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((f n : ℝ) - (k : ℝ) * (n : ℝ)) *
              (2 : ℝ) ^ ((k : ℝ) * β * (n : ℝ) - (k : ℝ)) =
            (2 : ℝ) ^
              ((f n : ℝ) - (k : ℝ) * (n : ℝ) + (k : ℝ) * β * (n : ℝ) - (k : ℝ) - 1) := by
        have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        rw [hhalf, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      exact (heq_pow ▸ hstep).trans hU_lower
    have hexp_lt :
        (f n : ℝ) - (k : ℝ) * (n : ℝ) + (k : ℝ) * β * (n : ℝ) - (k : ℝ) - 1 <
          α * (f n : ℝ) + (d : ℝ) := by
      by_contra hge
      push Not at hge
      have hpow_ge := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hge
      linarith [hlower_pow.trans_lt hU_lt]
    have h1subα : 0 < 1 - α := sub_pos.mpr hα1
    have hfn_lt : (f n : ℝ) < ((1 - β) / (1 - α)) * (k : ℝ) * (n : ℝ) + C_large := by
      have hmul : (f n : ℝ) * (1 - α) <
          (1 - β) * (k : ℝ) * (n : ℝ) + ((d : ℝ) + (k : ℝ) + 1) := by linarith
      have hdiv : (f n : ℝ) <
          ((1 - β) * (k : ℝ) * (n : ℝ) + ((d : ℝ) + (k : ℝ) + 1)) / (1 - α) :=
        (lt_div_iff₀ h1subα).mpr hmul
      have hrhs :
          ((1 - β) * (k : ℝ) * (n : ℝ) + ((d : ℝ) + (k : ℝ) + 1)) / (1 - α) =
            ((1 - β) / (1 - α)) * (k : ℝ) * (n : ℝ) + C_large := by
        dsimp only [C_large]
        field_simp [h1subα.ne']
      linarith
    have hC_le : C_large ≤ max (M₀ : ℝ) C_large := le_max_right _ _
    linarith

private lemma not_ext_of_gt_two_le {k : ℕ} (hk : 2 ≤ k) {α β : ℝ}
    (hgt : thresholdRatio k α < β) : (α, β) ∉ EXT k := by
  intro hext
  have hmem := hext
  rw [mem_EXT_iff] at hmem
  obtain ⟨_, ⟨hα0, hα1⟩, ⟨hβ0, hβ1⟩, _, _, _, _, _, _, _⟩ := hmem
  have hα_lt1 : α < 1 := by
    by_contra hge1
    have hα_eq1 : α = 1 := le_antisymm hα1 (not_lt.mp hge1)
    rw [hα_eq1, thresholdRatio_one_right (by omega)] at hgt
    linarith
  have hden_pos := one_add_sub_one_mul_pos (by omega : 1 ≤ k) hα0
  have hcross : (k : ℝ) * α < β * (1 + ((k : ℝ) - 1) * α) := by
    rw [thresholdRatio_def] at hgt
    exact (div_lt_iff₀ hden_pos).mp hgt
  have hβ_pos : 0 < β := by
    by_contra hle0
    have hβ0' : β = 0 := le_antisymm (not_lt.mp hle0) hβ0
    subst hβ0'
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    nlinarith
  have hlo_lt_β : max (thresholdRatio k α) 0 < β := max_lt hgt hβ_pos
  obtain ⟨qβ, hqβ_gt_max, hqβ_lt_β⟩ := exists_rat_btwn hlo_lt_β
  have hqβ0 : (0 : ℝ) < (qβ : ℝ) := (le_max_right _ _).trans_lt hqβ_gt_max
  have hqβ1 : (qβ : ℝ) < 1 := hqβ_lt_β.trans_le hβ1
  have hthr_lt_qβ : thresholdRatio k α < (qβ : ℝ) := (le_max_left _ _).trans_lt hqβ_gt_max
  have hcross_qβ : (k : ℝ) * α < (qβ : ℝ) * (1 + ((k : ℝ) - 1) * α) := by
    rw [thresholdRatio_def] at hthr_lt_qβ
    exact (div_lt_iff₀ hden_pos).mp hthr_lt_qβ
  have hγ_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * (qβ : ℝ) := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith
  have hα_lt_upper : α < min 1 ((qβ : ℝ) / ((k : ℝ) - ((k : ℝ) - 1) * (qβ : ℝ))) := by
    refine lt_min hα_lt1 ?_
    rw [lt_div_iff₀ hγ_pos]
    nlinarith
  obtain ⟨qα, hqα_gt_α, hqα_lt_min⟩ := exists_rat_btwn hα_lt_upper
  have hqα0 : (0 : ℝ) < (qα : ℝ) := hα0.trans_lt hqα_gt_α
  have hqα1 : (qα : ℝ) < 1 := hqα_lt_min.trans_le (min_le_left _ _)
  have hqα_lt_div : (qα : ℝ) < (qβ : ℝ) / ((k : ℝ) - ((k : ℝ) - 1) * (qβ : ℝ)) :=
    hqα_lt_min.trans_le (min_le_right _ _)
  have hthr_q_lt : thresholdRatio k (qα : ℝ) < (qβ : ℝ) := by
    have hden_qα := one_add_sub_one_mul_pos (by omega : 1 ≤ k) hqα0.le
    rw [thresholdRatio_def, div_lt_iff₀ hden_qα]
    have hmul := (lt_div_iff₀ hγ_pos).mp hqα_lt_div
    nlinarith
  have hext_q : ((qα : ℝ), (qβ : ℝ)) ∈ EXT k :=
    EXT.mono hext hqα_gt_α.le hqα1.le hqβ0.le hqβ_lt_β.le
  have hcorr := thm_graph_correspondence hk (isComputablePoint_cauchyRepReal_rat qα)
    (isComputablePoint_cauchyRepReal_rat qβ) hqα0.le hqα1.le hqβ0.le hqβ1.le
  obtain ⟨f, d, hC_wit⟩ := hcorr.2.mp (hcorr.1.mp hext_q)
  obtain ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ := prop_controlling_f hk hqα1 hqβ0 hC_wit
  let δ : ℝ := (qβ : ℝ) / (qα : ℝ) - ((1 - (qβ : ℝ)) / (1 - (qα : ℝ))) * (k : ℝ)
  have hδ_pos : 0 < δ := by
    have h1sub : 0 < 1 - (qα : ℝ) := sub_pos.mpr hqα1
    have hden_qα := one_add_sub_one_mul_pos (by omega : 1 ≤ k) hqα0.le
    have hcr := (div_lt_iff₀ hden_qα).mp (thresholdRatio_def k (qα : ℝ) ▸ hthr_q_lt)
    have hmul_pos : 0 < (qα : ℝ) * (1 - (qα : ℝ)) * δ := by
      have heq : (qα : ℝ) * (1 - (qα : ℝ)) * δ =
          (qβ : ℝ) * (1 + ((k : ℝ) - 1) * (qα : ℝ)) - (k : ℝ) * (qα : ℝ) := by
        dsimp only [δ]
        field_simp [hqα0.ne', h1sub.ne']
        ring
      linarith
    exact pos_of_mul_pos_right hmul_pos (mul_pos hqα0 h1sub).le
  obtain ⟨n, hn⟩ := exists_nat_gt ((C₁ + C₂ + 1) / δ)
  have hmul_n := (div_lt_iff₀ hδ_pos).mp hn
  have hlo := hC₁ n
  have hhi := hC₂ n
  have hdiff : δ * (n : ℝ) ≤ C₁ + C₂ := by
    dsimp only [δ]
    linarith
  linarith

private lemma not_ext_one_of_gt {α β : ℝ} (hgt : α < β) : (α, β) ∉ EXT 1 := by
  intro hext
  have hmem := hext
  rw [mem_EXT_iff] at hmem
  obtain ⟨_, ⟨hα0, _⟩, ⟨_, hβ1⟩, _, _, _, _, _, _, _⟩ := hmem
  obtain ⟨qα, hqα_gt, hqα_lt⟩ := exists_rat_btwn hgt
  obtain ⟨qβ, hqβ_gt, hqβ_lt⟩ := exists_rat_btwn hqα_lt
  have hqα0 : (0 : ℝ) < (qα : ℝ) := hα0.trans_lt hqα_gt
  have hqβ0 : (0 : ℝ) < (qβ : ℝ) := hqα0.trans hqβ_gt
  have hqβ1 : (qβ : ℝ) < 1 := hqβ_lt.trans_le hβ1
  have hqα1 : (qα : ℝ) < 1 := hqβ_gt.trans hqβ1
  have hext_q : ((qα : ℝ), (qβ : ℝ)) ∈ EXT 1 :=
    EXT.mono hext hqα_gt.le hqα1.le hqβ0.le hqβ_lt.le
  rw [mem_EXT_iff] at hext_q
  obtain ⟨_, _, _, f, Γ, d, hf, hinj, hΓ, hspec⟩ := hext_q
  obtain ⟨C₁, hC₁⟩ := rem_lower_bound_for_f hqα0 hqα1 hinj hΓ hspec
  obtain ⟨qm, hqm_gt, hqm_lt⟩ := exists_rat_btwn hqβ_gt
  have hqm0 : (0 : ℝ) < (qm : ℝ) := hqα0.trans hqm_gt
  have hqm1 : (qm : ℝ) < 1 := hqm_lt.trans hqβ1
  let b (n : ℕ) : ℕ := Nat.floor ((qm : ℝ) * (n : ℝ))
  have hb_comp : Computable b :=
    computable_natFloor_mul (isComputablePoint_cauchyRepReal_rat qm) hqm0.le
  let preCnt (n u_code : ℕ) : ℕ :=
    ((wordsOfLength (f n)).filter fun σ ↦ u_code.testBit (ofBits (Γ 0 σ))).length
  have hpre_comp : Computable₂ preCnt := by
    have hwords : Computable (fun p : ℕ × ℕ ↦ wordsOfLength (f p.1)) :=
      primrec_wordsOfLength.to_comp.comp (hf.comp Computable.fst)
    have htest : Computable₂ (fun (p : ℕ × ℕ) (σ : List Bool) ↦
        p.2.testBit (ofBits (Γ 0 σ))) :=
      (Primrec.nat_testBit.to_comp.comp
        (Computable.snd.comp Computable.fst)
        (primrec_ofBits.to_comp.comp ((hΓ 0).comp Computable.snd))).to₂
    have hmarked : Computable (fun p : ℕ × ℕ ↦
        (wordsOfLength (f p.1)).map (fun σ ↦ p.2.testBit (ofBits (Γ 0 σ)))) :=
      Computable.list_map hwords htest
    refine Computable₂.mk <| (primrec_boolListFilterId.to_comp.comp hmarked).of_eq
      fun ⟨n, u_code⟩ ↦ ?_
    dsimp only [preCnt]
    induction wordsOfLength (f n) with
    | nil => simp
    | cons σ tl ih =>
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      cases h : u_code.testBit (ofBits (Γ 0 σ)) <;> simp [ih]
  let goodMask (n u_code : ℕ) : Bool :=
    decide (b n ≤ n →
      u_code < 2 ^ (2 ^ n) ∧
      u_code.bitIndices.length ≤ 2 ^ b n ∧
      2 ^ (b n + f n) ≤ 2 ^ n * preCnt n u_code)
  have hgood_comp : Computable₂ goodMask := by
    have hbn_le : Computable (fun p : ℕ × ℕ ↦ decide (b p.1 ≤ p.1)) :=
      Primrec.nat_le.decide.to_comp.comp (hb_comp.comp Computable.fst) Computable.fst
    have h2n : Computable (fun p : ℕ × ℕ ↦ 2 ^ p.1) :=
      primrec_pow.to_comp.comp (Computable.const 2) Computable.fst
    have h22n : Computable (fun p : ℕ × ℕ ↦ 2 ^ (2 ^ p.1)) :=
      primrec_pow.to_comp.comp (Computable.const 2) h2n
    have h2bn : Computable (fun p : ℕ × ℕ ↦ 2 ^ b p.1) :=
      primrec_pow.to_comp.comp (Computable.const 2) (hb_comp.comp Computable.fst)
    have hlt_u : Computable (fun p : ℕ × ℕ ↦ decide (p.2 < 2 ^ (2 ^ p.1))) :=
      Primrec.nat_lt.decide.to_comp.comp Computable.snd h22n
    have hlen_u : Computable (fun p : ℕ × ℕ ↦ decide (p.2.bitIndices.length ≤ 2 ^ b p.1)) :=
      Primrec.nat_le.decide.to_comp.comp
        (Primrec.list_length.to_comp.comp (Primrec.nat_bitIndices.to_comp.comp Computable.snd)) h2bn
    have hlhs : Computable (fun p : ℕ × ℕ ↦ 2 ^ (b p.1 + f p.1)) :=
      primrec_pow.to_comp.comp (Computable.const 2)
        (Primrec.nat_add.to_comp.comp (hb_comp.comp Computable.fst) (hf.comp Computable.fst))
    have hrhs : Computable (fun p : ℕ × ℕ ↦ 2 ^ p.1 * preCnt p.1 p.2) :=
      Primrec.nat_mul.to_comp.comp h2n (hpre_comp.comp Computable.fst Computable.snd)
    have hge_cnt : Computable (fun p : ℕ × ℕ ↦
        decide (2 ^ (b p.1 + f p.1) ≤ 2 ^ p.1 * preCnt p.1 p.2)) :=
      Primrec.nat_le.decide.to_comp.comp hlhs hrhs
    have hand := Primrec.and.to_comp.comp hlt_u (Primrec.and.to_comp.comp hlen_u hge_cnt)
    have himp := Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hbn_le) hand
    refine Computable₂.mk (himp.of_eq fun ⟨n, u⟩ ↦ ?_)
    dsimp [goodMask]
    by_cases h1 : b n ≤ n <;>
      by_cases h2 : u < 2 ^ (2 ^ n) <;>
      by_cases h3 : u.bitIndices.length ≤ 2 ^ b n <;>
      by_cases h4 : 2 ^ (b n + f n) ≤ 2 ^ n * preCnt n u <;>
      simp [h1, h2, h3, h4]
  have hex_mask : ∀ n : ℕ, ∃ u_code : ℕ, goodMask n u_code = true := by
    intro n
    by_cases hbn : b n ≤ n
    · let V : Finset (Fin (2 ^ n)) := Finset.univ
      let w (v : Fin (2 ^ n)) : ℕ :=
        ((wordsOfLength (f n)).filter fun σ ↦ ofBits (Γ 0 σ) = v.1).length
      have hm_le : 2 ^ b n ≤ #V := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by decide) hbn
      obtain ⟨A, _, hA_card, _, hA_avg⟩ := exists_subset_largest_sum V w (2 ^ b n) hm_le
      have hsum_V : ∑ v ∈ V, w v = 2 ^ f n := by
        have hlen_w : ∀ v : Fin (2 ^ n), w v =
            #((wordsOfLength (f n)).toFinset.filter fun σ ↦ ofBits (Γ 0 σ) = v.1) := by
          intro v
          dsimp only [w]
          rw [← List.toFinset_card_of_nodup ((nodup_wordsOfLength (f n)).filter _)]
          congr 1; ext σ; simp
        simp_rw [hlen_w]
        calc
          ∑ v ∈ V, #((wordsOfLength (f n)).toFinset.filter fun σ ↦ ofBits (Γ 0 σ) = v.1)
            = ∑ v ∈ V, ∑ σ ∈ (wordsOfLength (f n)).toFinset,
                if ofBits (Γ 0 σ) = v.1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ ↦ Finset.card_filter _ _
          _ = ∑ σ ∈ (wordsOfLength (f n)).toFinset,
                ∑ v ∈ V, if ofBits (Γ 0 σ) = v.1 then 1 else 0 := Finset.sum_comm
          _ = ∑ _σ ∈ (wordsOfLength (f n)).toFinset, 1 := by
              refine Finset.sum_congr rfl fun σ hσ ↦ ?_
              have hlenσ : σ.length = f n :=
                mem_wordsOfLength.mp (List.mem_toFinset.mp hσ)
              have hlenΓ : (Γ 0 σ).length = n := (hspec n σ hlenσ).1 0
              have hlt : ofBits (Γ 0 σ) < 2 ^ n := hlenΓ ▸ ofBits_lt_two_pow_length (Γ 0 σ)
              let v₀ : Fin (2 ^ n) := ⟨ofBits (Γ 0 σ), hlt⟩
              have hfil : V.filter (fun v : Fin (2 ^ n) ↦ ofBits (Γ 0 σ) = v.1) = {v₀} := by
                ext v
                simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ congrArg Fin.val h.symm⟩
              rw [← Finset.card_filter, hfil, Finset.card_singleton]
          _ = #((wordsOfLength (f n)).toFinset) := by simp
          _ = 2 ^ f n := by
              have hset_eq : (wordsOfLength (f n)).toFinset = stringsOfLength (f n) := by
                ext σ
                rw [List.mem_toFinset, mem_wordsOfLength, mem_stringsOfLength]
              rw [hset_eq, card_stringsOfLength]
      let S : Finset ℕ := A.map ⟨Fin.val, Fin.val_injective⟩
      let u_code : ℕ := Finset.equivBitIndices.symm S
      have hu_lt : u_code < 2 ^ (2 ^ n) := by
        have hsum : u_code = ∑ x ∈ S, 2 ^ x := Finset.equivBitIndices_symm_apply S
        have hsub : S ⊆ Finset.range (2 ^ n) := by
          intro x hx
          obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
          exact Finset.mem_range.mpr v.2
        calc
          u_code ≤ ∑ x ∈ Finset.range (2 ^ n), 2 ^ x := hsum ▸ Finset.sum_le_sum_of_subset hsub
          _ < 2 ^ (2 ^ n) := Nat.geomSum_lt (by decide) fun _ hx ↦ Finset.mem_range.mp hx
      have hS_eq : u_code.bitIndices.toFinset = S := by
        have happ := Finset.equivBitIndices.apply_symm_apply S
        rwa [Finset.equivBitIndices_apply] at happ
      have hlen_bit : u_code.bitIndices.length = 2 ^ b n := by
        rw [← List.toFinset_card_of_nodup u_code.bitIndices_nodup, hS_eq, Finset.card_map, hA_card]
      have hpre_eq : preCnt n u_code = ∑ v ∈ A, w v := by
        have h1 : preCnt n u_code =
            #((wordsOfLength (f n)).toFinset.filter fun σ ↦
              u_code.testBit (ofBits (Γ 0 σ)) = true) := by
          dsimp only [preCnt]
          rw [← List.toFinset_card_of_nodup ((nodup_wordsOfLength (f n)).filter _)]
          congr 1; ext σ; simp
        have h2 : ∑ v ∈ A, w v =
            ∑ v ∈ A, #((wordsOfLength (f n)).toFinset.filter fun σ ↦ ofBits (Γ 0 σ) = v.1) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp only [w]
          rw [← List.toFinset_card_of_nodup ((nodup_wordsOfLength (f n)).filter _)]
          congr 1; ext σ; simp
        rw [h1, h2]
        symm
        calc
          ∑ v ∈ A, #((wordsOfLength (f n)).toFinset.filter fun σ ↦ ofBits (Γ 0 σ) = v.1)
            = ∑ v ∈ A, ∑ σ ∈ (wordsOfLength (f n)).toFinset,
                if ofBits (Γ 0 σ) = v.1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ ↦ Finset.card_filter _ _
          _ = ∑ σ ∈ (wordsOfLength (f n)).toFinset,
                ∑ v ∈ A, if ofBits (Γ 0 σ) = v.1 then 1 else 0 := Finset.sum_comm
          _ = ∑ σ ∈ (wordsOfLength (f n)).toFinset,
                if u_code.testBit (ofBits (Γ 0 σ)) = true then 1 else 0 := by
              refine Finset.sum_congr rfl fun σ hσ ↦ ?_
              have hlenσ : σ.length = f n :=
                mem_wordsOfLength.mp (List.mem_toFinset.mp hσ)
              have hlenΓ : (Γ 0 σ).length = n := (hspec n σ hlenσ).1 0
              have hlt : ofBits (Γ 0 σ) < 2 ^ n := hlenΓ ▸ ofBits_lt_two_pow_length (Γ 0 σ)
              let v₀ : Fin (2 ^ n) := ⟨ofBits (Γ 0 σ), hlt⟩
              have hiff : u_code.testBit v₀.1 = true ↔ v₀ ∈ A := by
                rw [← Nat.mem_bitIndices, ← List.mem_toFinset, hS_eq]
                simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk]
                exact ⟨fun ⟨a, ha, heq⟩ ↦ Fin.ext heq ▸ ha, fun hv ↦ ⟨v₀, hv, rfl⟩⟩
              by_cases hvA : v₀ ∈ A
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hvA) h]
                have hfil : A.filter (fun v : Fin (2 ^ n) ↦ v₀.1 = v.1) = {v₀} := by
                  ext v
                  simp only [Finset.mem_filter, Finset.mem_singleton]
                  exact ⟨fun ⟨_, heq⟩ ↦ Fin.ext heq.symm,
                    fun heq ↦ ⟨heq ▸ hvA, congrArg Fin.val heq.symm⟩⟩
                rw [← Finset.card_filter, hfil, Finset.card_singleton]
              · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hvA (hiff.mp h))]
                refine Finset.sum_eq_zero fun v hv ↦ ?_
                have hne : v₀.1 ≠ v.1 := fun heq ↦ hvA (Fin.ext heq ▸ hv)
                exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hne
          _ = #((wordsOfLength (f n)).toFinset.filter fun σ ↦
                u_code.testBit (ofBits (Γ 0 σ)) = true) := (Finset.card_filter _ _).symm
      refine ⟨u_code, ?_⟩
      simp only [goodMask, decide_eq_true_iff]
      intro _
      refine ⟨hu_lt, hlen_bit.le, ?_⟩
      rw [hpre_eq]
      rw [hsum_V, Finset.card_univ, Fintype.card_fin, ← pow_add] at hA_avg
      exact hA_avg
    · exact ⟨0, by simp [goodMask, hbn]⟩
  let u_m (n : ℕ) : ℕ := Nat.find (hex_mask n)
  have hu_comp : Computable u_m := computable_find hgood_comp hex_mask
  let U_set (n : ℕ) : Set (List Bool) :=
    {τ | τ.length = n ∧ (u_m n).testBit (ofBits τ) = true}
  have hU_re : REPred (fun p : ℕ × List Bool ↦ p.2 ∈ U_set p.1) := by
    have hcomp : ComputablePred (fun p : ℕ × List Bool ↦
        p.2.length = p.1 ∧ (u_m p.1).testBit (ofBits p.2) = true) := by
      have h1 : Computable (fun p : ℕ × List Bool ↦ decide (p.2.length = p.1)) :=
        Primrec.eq.decide.to_comp.comp
          (Primrec.list_length.to_comp.comp Computable.snd) Computable.fst
      have h2 : Computable (fun p : ℕ × List Bool ↦ (u_m p.1).testBit (ofBits p.2)) :=
        Primrec.nat_testBit.to_comp.comp (hu_comp.comp Computable.fst)
          (primrec_ofBits.to_comp.comp Computable.snd)
      refine ⟨inferInstance, (Primrec.and.to_comp.comp h1 h2).of_eq fun ⟨n, τ⟩ ↦ ?_⟩
      dsimp only
      by_cases hl : τ.length = n <;>
        by_cases hb : (u_m n).testBit (ofBits τ) = true <;>
        simp [hl, hb]
    exact hcomp.to_re
  have hbn_le_n : ∀ n : ℕ, b n ≤ n := fun n ↦ by
    have h1 : (qm : ℝ) * (n : ℝ) ≤ (n : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg n) hqm1.le
    have hfl : (b n : ℝ) ≤ (qm : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast hfl.trans h1
  have hU_fin : ∀ n ≥ 1, (U_set n).Finite ∧ Nat.card (U_set n) ≤ 2 ^ b n := by
    intro n _
    have hspec_u := (decide_eq_true_iff.mp (Nat.find_spec (hex_mask n))) (hbn_le_n n)
    let L : List (List Bool) := (u_m n).bitIndices.map (padBits n)
    have hsub : U_set n ⊆ (L.toFinset : Set (List Bool)) := by
      intro τ ⟨hlen, hbit⟩
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      exact ⟨ofBits τ, Nat.mem_bitIndices.mpr hbit, hlen ▸ padBits_length_ofBits τ⟩
    refine ⟨L.toFinset.finite_toSet.subset hsub, ?_⟩
    calc
      Nat.card (U_set n) ≤ Nat.card (L.toFinset : Set (List Bool)) :=
        Nat.card_mono L.toFinset.finite_toSet hsub
      _ = L.toFinset.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      _ ≤ L.length := List.toFinset_card_le L
      _ = (u_m n).bitIndices.length := List.length_map _
      _ ≤ 2 ^ b n := hspec_u.2.1
  obtain ⟨c_u, hc_u⟩ := (prop_small_ce_sets hU_re (fun n hn ↦ (hU_fin n hn).1)
    (fun n hn ↦ (hU_fin n hn).2)).2
  let slope_diff : ℝ := (qβ : ℝ) / (qα : ℝ) - (1 - (qm : ℝ)) / (1 - (qα : ℝ))
  have hslope_pos : 0 < slope_diff := by
    have h1sub : 0 < 1 - (qα : ℝ) := sub_pos.mpr hqα1
    have hmul_pos : 0 < (qα : ℝ) * (1 - (qα : ℝ)) * slope_diff := by
      have heq : (qα : ℝ) * (1 - (qα : ℝ)) * slope_diff =
          (qβ : ℝ) * (1 - (qα : ℝ)) - (qα : ℝ) * (1 - (qm : ℝ)) := by
        dsimp only [slope_diff]
        field_simp [hqα0.ne', h1sub.ne']
      nlinarith
    exact pos_of_mul_pos_right hmul_pos (mul_pos hqα0 h1sub).le
  have hev_contr : ∀ᶠ n : ℕ in atTop, False := by
    have hgap_pos : 0 < (qβ : ℝ) - (qm : ℝ) := sub_pos.mpr hqm_lt
    let γ_gap : ℝ := ((qβ : ℝ) - (qm : ℝ)) / 4
    have hγ_gap : 0 < γ_gap := by dsimp [γ_gap]; linarith
    have hl := Real.isLittleO_log_id_atTop.bound (show 0 < γ_gap * Real.log 2 by positivity)
    have hev_log := tendsto_natCast_atTop_atTop.eventually hl
    have hev_lin1 :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop
        (show 0 < 2 * γ_gap by positivity)).atTop_add
        (tendsto_const_nhds (x := -((c_u : ℝ) + (d : ℝ) + 1)))).eventually
          (eventually_gt_atTop 0)
    have hev_lin2 :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop hslope_pos).atTop_add
        (tendsto_const_nhds (x := -(C₁ + ((d : ℝ) + 3) / (1 - (qα : ℝ)) + 1)))).eventually
          (eventually_gt_atTop 0)
    filter_upwards [hev_log, hev_lin1, hev_lin2, eventually_ge_atTop 2] with
      n hn_log hn_lin1 hn_lin2 hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog2_le : 2 * (Nat.log2 n : ℝ) ≤ 2 * γ_gap * (n : ℝ) := by
      have hpow : ((2 ^ Nat.log2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.log2_self_le (by omega)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      rw [id_eq, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))),
        Real.norm_of_nonneg hn_pos.le] at hn_log
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hdiv := (le_div_iff₀ hlog2_pos).mpr (hlog.trans hn_log)
      have hrhs : γ_gap * Real.log 2 * (n : ℝ) / Real.log 2 = γ_gap * (n : ℝ) := by
        field_simp [hlog2_pos.ne']
      rw [hrhs] at hdiv
      linarith
    have hC_lt_qβ : ∀ τ ∈ U_set n, (plainComplexity τ : ℝ) < (qβ : ℝ) * (n : ℝ) - (d : ℝ) := by
      intro τ hτ
      have hc := hc_u n (by omega) τ hτ
      have hcR : (plainComplexity τ : ℝ) ≤ (b n : ℝ) + 2 * (Nat.log2 n : ℝ) + (c_u : ℝ) := by
        exact_mod_cast hc
      have hb_le : (b n : ℝ) ≤ (qm : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
      dsimp only [γ_gap] at hlog2_le hn_lin1
      linarith
    let P_fin : Finset (List Bool) :=
      ((wordsOfLength (f n)).filter fun σ ↦ (u_m n).testBit (ofBits (Γ 0 σ))).toFinset
    have hP_card : P_fin.card = preCnt n (u_m n) :=
      List.toFinset_card_of_nodup ((nodup_wordsOfLength (f n)).filter _)
    have hP_low : ∀ σ ∈ P_fin, (plainComplexity σ : ℝ) < (qα : ℝ) * (f n : ℝ) + (d : ℝ) := by
      intro σ hσ
      rw [List.mem_toFinset, List.mem_filter, mem_wordsOfLength] at hσ
      obtain ⟨hlenσ, hbit⟩ := hσ
      by_contra hge
      push Not at hge
      rw [← hlenσ] at hge
      obtain ⟨i, hi⟩ := (hspec n σ hlenσ).2 hge
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have hlenΓ : (Γ 0 σ).length = n := (hspec n σ hlenσ).1 0
      rw [hlenΓ] at hi
      have hlt := hC_lt_qβ (Γ 0 σ) ⟨hlenΓ, hbit⟩
      linarith
    have hP_card_lt : (P_fin.card : ℝ) < (2 : ℝ) ^ ((qα : ℝ) * (f n : ℝ) + (d : ℝ) + 1) :=
      fact_measureC_lt_real hP_low
    have hspec_u := (decide_eq_true_iff.mp (Nat.find_spec (hex_mask n))) (hbn_le_n n)
    have hpre_ge : ((2 ^ (b n + f n) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) * (P_fin.card : ℝ) := by
      rw [hP_card]
      exact_mod_cast hspec_u.2.2
    have hlhs_pow : (2 : ℝ) ^ ((b n : ℝ) + (f n : ℝ)) ≤
        (2 : ℝ) ^ ((n : ℝ) + (qα : ℝ) * (f n : ℝ) + (d : ℝ) + 1) := by
      have h1 : ((2 ^ (b n + f n) : ℕ) : ℝ) = (2 : ℝ) ^ ((b n : ℝ) + (f n : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
      have h2 : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ ((qα : ℝ) * (f n : ℝ) + (d : ℝ) + 1) =
          (2 : ℝ) ^ ((n : ℝ) + (qα : ℝ) * (f n : ℝ) + (d : ℝ) + 1) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have h3 : ((2 ^ n : ℕ) : ℝ) * (P_fin.card : ℝ) <
          ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ ((qα : ℝ) * (f n : ℝ) + (d : ℝ) + 1) :=
        mul_lt_mul_of_pos_left hP_card_lt (by positivity)
      exact (h1 ▸ hpre_ge).trans (h2 ▸ h3.le)
    have hexp_le : (b n : ℝ) + (f n : ℝ) ≤
        (n : ℝ) + (qα : ℝ) * (f n : ℝ) + (d : ℝ) + 1 := by
      by_contra hgt_e
      push Not at hgt_e
      have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hgt_e
      linarith
    have hb_gt : (qm : ℝ) * (n : ℝ) - 1 < (b n : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((qm : ℝ) * (n : ℝ))
      change (qm : ℝ) * (n : ℝ) < (b n : ℝ) + 1 at hlt
      linarith
    have h1sub : 0 < 1 - (qα : ℝ) := sub_pos.mpr hqα1
    have hfn_upper : (f n : ℝ) ≤
        ((1 - (qm : ℝ)) / (1 - (qα : ℝ))) * (n : ℝ) + ((d : ℝ) + 3) / (1 - (qα : ℝ)) := by
      have hmul : (f n : ℝ) * (1 - (qα : ℝ)) ≤
          (1 - (qm : ℝ)) * (n : ℝ) + ((d : ℝ) + 3) := by linarith
      have hdiv := (le_div_iff₀ h1sub).mpr hmul
      have hrhs : ((1 - (qm : ℝ)) * (n : ℝ) + ((d : ℝ) + 3)) / (1 - (qα : ℝ)) =
          ((1 - (qm : ℝ)) / (1 - (qα : ℝ))) * (n : ℝ) +
            ((d : ℝ) + 3) / (1 - (qα : ℝ)) := by
        field_simp [h1sub.ne']
      linarith
    have hfn_lower := hC₁ n
    dsimp only [slope_diff] at hn_lin2
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_contr
  exact hN N le_rfl

/-- Impossibility of total extraction above the threshold curve: for every `k ≥ 1`, if
`thresholdRatio k α < β`, then `(α, β) ∉ EXT k`. -/
theorem cor_not_ext_of_gt {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hgt : thresholdRatio k α < β) : (α, β) ∉ EXT k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [thresholdRatio_one] at hgt
    exact not_ext_one_of_gt hgt
  · exact not_ext_of_gt_two_le hk2 hgt

end ControllingF

end Papers.arxiv_1806_05936

end
