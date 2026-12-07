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

public import Papers.arxiv_1806_05936.KolmogorovPrelims
public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import Mathlib.Computability.RE

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.ComputableAnalysis.OracleReal
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import PaperLib.Computability.KolmogorovComplexity.Symmetry
import PaperLib.Computability.Primrec.Arithmetic

/-!
# Computable Real Scaling and Corollary 2.3

This module provides computable rational/real floor and ceiling machinery for computable reals and
proves Corollary 2.3 (`cor_seq_ceC`) and computable dyadic-window approximations to
`2 ^ (a * n + c)`.

## Main declarations

- `Papers.arxiv_1806_05936.computable_rat_natFloor`,
  `Papers.arxiv_1806_05936.computable_rat_natCeil`: computability of `Nat.floor` and `Nat.ceil`
  on `ℚ`.
- `Papers.arxiv_1806_05936.computable_natFloor_mul`,
  `Papers.arxiv_1806_05936.computable_natCeil_mul`: computability of `n ↦ ⌊x * n⌋₊` and
  `n ↦ ⌈x * n⌉₊` for computable `x ≥ 0`.
- `Papers.arxiv_1806_05936.plainComplexityNatCond_ceil_mul_add_le`: `C(n | ⌈x * n⌉₊ + b) = O(1)`
  for computable `x > 0`.
- `Papers.arxiv_1806_05936.cor_seq_ceC`, `Papers.arxiv_1806_05936.cor_seq_ceC_add`:
  Corollary 2.3 (and shifted version) for uniformly c.e. sets of size `≤ 2 ^ (α * n + b)`.
- `Papers.arxiv_1806_05936.exists_computable_rat_two_pow_Ioo`: computable rational sequence
  strictly inside `(2 ^ (a * n + c - 1), 2 ^ (a * n + c))` for computable `a`.

## Source correspondence

- `dimension_extractors_6.tex`:
  Corollary 2.3 (L366–374), computable search in Theorem 3.5 (L447, L451),
  and computability of `n ↦ ⌊(β / α) * n⌋` in Theorem 4.4 (L1050).
- Adapted from `arXiv:1806.05936v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1806_05936

open Computability Encodable Denumerable

section RationalFloorCeil

/-- Computing `Nat.floor q` for rational `q : ℚ` is computable. -/
theorem computable_rat_natFloor : Computable (fun q : ℚ ↦ Nat.floor q) := by
  have hcond : ComputablePred fun q : ℚ ↦ (0 : ℚ) ≤ q :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (Computable.const (0 : ℚ)).pair Computable.id, fun _ ↦ Iff.rfl⟩
      computablePred_rat_le
  have hdiv : Computable (fun q : ℚ ↦ q.num.natAbs / q.den) :=
    Primrec.nat_div.to_comp.comp
      (primrec_int_natAbs.to_comp.comp computable_rat_num) computable_rat_den
  have hq : Computable (fun q : ℚ ↦ cond (decide ((0 : ℚ) ≤ q)) (q.num.natAbs / q.den) 0) :=
    Computable.cond hcond.decide hdiv (Computable.const 0)
  refine hq.of_eq fun q ↦ ?_
  by_cases h0 : (0 : ℚ) ≤ q
  · simp only [h0, decide_true, Bool.cond_true]
    symm
    refine (Nat.floor_eq_iff h0).mpr ⟨?_, ?_⟩
    · have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr h0
      have hdiv_le : q.num.natAbs / q.den * q.den ≤ q.num.natAbs := Nat.div_mul_le_self _ _
      have hden_pos : (0 : ℚ) < q.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
      conv_rhs => rw [← Rat.num_div_den q]
      rw [le_div_iff₀ hden_pos]
      have hnatZ : ((q.num.natAbs / q.den * q.den : ℕ) : ℤ) ≤ (q.num.natAbs : ℤ) :=
        Nat.cast_le.mpr hdiv_le
      rw [Int.natCast_natAbs, abs_of_nonneg hnum] at hnatZ
      have hQ := (Int.cast_le (R := ℚ)).mpr hnatZ
      rwa [Int.cast_natCast, Nat.cast_mul] at hQ
    · have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr h0
      have hden_posN : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
      have hlt : q.num.natAbs < (q.num.natAbs / q.den + 1) * q.den := by
        have hmod := Nat.div_add_mod q.num.natAbs q.den
        have hmlt := Nat.mod_lt q.num.natAbs hden_posN
        rw [add_mul, one_mul, mul_comm]
        omega
      have hden_pos : (0 : ℚ) < q.den := Nat.cast_pos.mpr hden_posN
      conv_lhs => rw [← Rat.num_div_den q]
      rw [div_lt_iff₀ hden_pos]
      have hltZ : (q.num.natAbs : ℤ) < (((q.num.natAbs / q.den + 1) * q.den : ℕ) : ℤ) :=
        Nat.cast_lt.mpr hlt
      rw [Int.natCast_natAbs, abs_of_nonneg hnum] at hltZ
      have hQ := (Int.cast_lt (R := ℚ)).mpr hltZ
      rwa [Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hQ
  · have hle : q ≤ 0 := le_of_not_ge h0
    simp only [h0, decide_false, Bool.cond_false, Nat.floor_of_nonpos hle]

/-- Computing `Nat.ceil q` for rational `q : ℚ` is computable. -/
theorem computable_rat_natCeil : Computable (fun q : ℚ ↦ Nat.ceil q) := by
  have hcond : ComputablePred fun q : ℚ ↦ (0 : ℚ) ≤ q :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (Computable.const (0 : ℚ)).pair Computable.id, fun _ ↦ Iff.rfl⟩
      computablePred_rat_le
  have hdiv : Computable (fun q : ℚ ↦ (q.num.natAbs + q.den - 1) / q.den) :=
    Primrec.nat_div.to_comp.comp
      (Primrec.nat_sub.to_comp.comp
        (Primrec.nat_add.to_comp.comp (primrec_int_natAbs.to_comp.comp computable_rat_num)
          computable_rat_den)
        (Computable.const 1))
      computable_rat_den
  have hq : Computable (fun q : ℚ ↦
      cond (decide ((0 : ℚ) ≤ q)) ((q.num.natAbs + q.den - 1) / q.den) 0) :=
    Computable.cond hcond.decide hdiv (Computable.const 0)
  refine hq.of_eq fun q ↦ ?_
  by_cases h0 : (0 : ℚ) ≤ q
  · simp only [h0, decide_true, Bool.cond_true]
    symm
    have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr h0
    have hden_pos : (0 : ℚ) < q.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
    by_cases hq0 : q = 0
    · subst hq0; simp
    · have hqpos : 0 < q := lt_of_le_of_ne h0 (Ne.symm hq0)
      have hnum_pos : 0 < q.num.natAbs := by
        have : (0 : ℤ) < q.num := Rat.num_pos.mpr hqpos
        omega
      have hden_posN : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
      have hdiv_pos : 0 < (q.num.natAbs + q.den - 1) / q.den :=
        Nat.div_pos (by omega) hden_posN
      refine (Nat.ceil_eq_iff hdiv_pos.ne').mpr ⟨?_, ?_⟩
      · have h1 : ((q.num.natAbs + q.den - 1) / q.den - 1) * q.den < q.num.natAbs := by
          have hlt := Nat.div_mul_le_self (q.num.natAbs + q.den - 1) q.den
          rw [Nat.sub_mul, one_mul]
          omega
        have h1Z : (((((q.num.natAbs + q.den - 1) / q.den - 1) * q.den : ℕ) : ℤ)) <
            (q.num.natAbs : ℤ) := Nat.cast_lt.mpr h1
        rw [Int.natCast_natAbs, abs_of_nonneg hnum] at h1Z
        have h1Q := (Int.cast_lt (R := ℚ)).mpr h1Z
        rw [Int.cast_natCast, Nat.cast_mul] at h1Q
        conv_rhs => rw [← Rat.num_div_den q]
        rw [lt_div_iff₀ hden_pos]
        exact h1Q
      · have h2 : q.num.natAbs ≤ (q.num.natAbs + q.den - 1) / q.den * q.den := by
          have hmod := Nat.div_add_mod (q.num.natAbs + q.den - 1) q.den
          have hmlt := Nat.mod_lt (q.num.natAbs + q.den - 1) hden_posN
          rw [mul_comm] at hmod
          omega
        have h2Z : (q.num.natAbs : ℤ) ≤
            ((((q.num.natAbs + q.den - 1) / q.den * q.den : ℕ) : ℤ)) := Nat.cast_le.mpr h2
        rw [Int.natCast_natAbs, abs_of_nonneg hnum] at h2Z
        have h2Q := (Int.cast_le (R := ℚ)).mpr h2Z
        rw [Int.cast_natCast, Nat.cast_mul] at h2Q
        conv_lhs => rw [← Rat.num_div_den q]
        rw [div_le_iff₀ hden_pos]
        exact h2Q
  · have hle : q ≤ 0 := le_of_not_ge h0
    simp only [h0, decide_false, Bool.cond_false, Nat.ceil_eq_zero.mpr hle]

end RationalFloorCeil

section RealScaling

private def scaleInterval (μ : ℕ → ℚ) (s : ℤ) (n ℓ : ℕ) : ℚ :=
  (n : ℚ) * μ ℓ + (s : ℚ) * ((n : ℚ) * (2 : ℚ) ^ (-(ℓ : ℤ)))

private lemma computable₂_scaleInterval {μ : ℕ → ℚ} (hμ : Computable μ) (s : ℤ) :
    Computable₂ (scaleInterval μ s) := by
  have hpow : Computable (fun p : ℕ × ℕ ↦ (2 : ℚ) ^ (-(p.2 : ℤ))) :=
    computable_rat_zpow.comp (Computable.const (2 : ℚ))
      (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp Computable.snd))
  have hterm := computable_rat_mul.comp (Computable.const (s : ℚ))
    (computable_rat_mul.comp (computable_rat_ofNat.comp Computable.fst) hpow)
  have hmain := computable_rat_mul.comp (computable_rat_ofNat.comp Computable.fst)
    (hμ.comp Computable.snd)
  exact (computable_rat_add.comp hmain hterm).to₂

/-- If `x ≥ 0` is a computable real, then `n ↦ ⌊x * n⌋₊` is computable. -/
theorem computable_natFloor_mul {x : ℝ} (hx : cauchyRepReal.IsComputablePoint x)
    (hx0 : 0 ≤ x) : Computable (fun n : ℕ ↦ Nat.floor (x * (n : ℝ))) := by
  by_cases hrat : ∃ q : ℚ, x = q
  · obtain ⟨q, rfl⟩ := hrat
    have hcomp : Computable (fun n : ℕ ↦ Nat.floor (q * (n : ℚ))) :=
      computable_rat_natFloor.comp
        (computable_rat_mul.comp (Computable.const q) computable_rat_ofNat)
    refine hcomp.of_eq fun n ↦ ?_
    have heq : ((q * (n : ℚ) : ℚ) : ℝ) = (q : ℝ) * (n : ℝ) := by push_cast; rfl
    rw [← heq]
    by_cases h0 : (0 : ℚ) ≤ q * (n : ℚ)
    · symm
      refine (Nat.floor_eq_iff (by exact_mod_cast h0)).mpr ⟨?_, ?_⟩
      · exact_mod_cast Nat.floor_le h0
      · exact_mod_cast Nat.lt_floor_add_one (q * (n : ℚ))
    · have hle : q * (n : ℚ) ≤ 0 := le_of_not_ge h0
      rw [Nat.floor_of_nonpos hle, Nat.floor_of_nonpos (by exact_mod_cast hle)]
  · push Not at hrat
    obtain ⟨μ, hμ_comp, _, hμ_bnd⟩ :=
      isOracleComputableReal_iff.mp
        (isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mpr hx)
    have hlo_comp : Computable₂ (scaleInterval μ (-1)) := computable₂_scaleInterval hμ_comp (-1)
    have hhi_comp : Computable₂ (scaleInterval μ 1) := computable₂_scaleInterval hμ_comp 1
    have hpred : ComputablePred fun p : ℕ × ℕ ↦
        Nat.floor (scaleInterval μ (-1) p.1 p.2) = Nat.floor (scaleInterval μ 1 p.1 p.2) :=
      ComputablePred.computable_of_manyOneReducible
        ⟨fun p ↦ (Nat.floor (scaleInterval μ (-1) p.1 p.2),
            Nat.floor (scaleInterval μ 1 p.1 p.2)),
          (computable_rat_natFloor.comp hlo_comp).pair
            (computable_rat_natFloor.comp hhi_comp),
          fun _ ↦ Iff.rfl⟩
        Primrec.eq.computablePred
    have hfind_ex : ∀ n : ℕ, ∃ ℓ : ℕ,
        Nat.floor (scaleInterval μ (-1) n ℓ) = Nat.floor (scaleInterval μ 1 n ℓ) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · exact ⟨0, by simp [scaleInterval]⟩
      · have hnot_int : ∀ m : ℕ, x * (n : ℝ) ≠ (m : ℝ) := by
          intro m heq
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          apply hrat ((m : ℚ) / (n : ℚ))
          push_cast
          exact (eq_div_iff hn0).mpr heq
        let k : ℕ := Nat.floor (x * (n : ℝ))
        have hk_lt : (k : ℝ) < x * (n : ℝ) :=
          lt_of_le_of_ne (Nat.floor_le (mul_nonneg hx0 (Nat.cast_nonneg n))) (hnot_int k).symm
        have hk1_lt : x * (n : ℝ) < (k + 1 : ℝ) := by
          simpa using Nat.lt_floor_add_one (x * (n : ℝ))
        let δ : ℝ := min (x * (n : ℝ) - k) ((k + 1 : ℝ) - x * (n : ℝ))
        have hδ : 0 < δ := lt_min (sub_pos.mpr hk_lt) (sub_pos.mpr hk1_lt)
        have hpow0 : Filter.Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) ^ (-(ℓ : ℤ))) Filter.atTop (nhds 0) := by
          rw [show (fun ℓ : ℕ ↦ (2 : ℝ) ^ (-(ℓ : ℤ))) = fun ℓ : ℕ ↦ (1 / 2 : ℝ) ^ ℓ by
            funext ℓ; rw [zpow_neg, zpow_natCast, one_div, inv_pow]]
          exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        have hlim : Filter.Tendsto (fun ℓ : ℕ ↦ 2 * (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)))
            Filter.atTop (nhds 0) := by
          simpa using hpow0.const_mul (2 * (n : ℝ))
        obtain ⟨ℓ, hℓ⟩ := (hlim.eventually (eventually_lt_nhds hδ)).exists
        have herr : |(n : ℝ) * (μ ℓ : ℝ) - x * (n : ℝ)| < (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
          rw [show (n : ℝ) * (μ ℓ : ℝ) - x * (n : ℝ) = (n : ℝ) * ((μ ℓ : ℝ) - x) by ring,
            abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
          exact mul_lt_mul_of_pos_left (hμ_bnd ℓ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        have hlo_gt : (k : ℝ) < (scaleInterval μ (-1) n ℓ : ℝ) := by
          have h1 : δ ≤ x * (n : ℝ) - k := min_le_left _ _
          have h2 : ((scaleInterval μ (-1) n ℓ : ℝ)) =
              (n : ℝ) * (μ ℓ : ℝ) - (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
            push_cast [scaleInterval]; ring
          linarith [(abs_lt.mp herr).1]
        have hhi_lt : (scaleInterval μ 1 n ℓ : ℝ) < (k + 1 : ℝ) := by
          have h1 : δ ≤ (k + 1 : ℝ) - x * (n : ℝ) := min_le_right _ _
          have h2 : ((scaleInterval μ 1 n ℓ : ℝ)) =
              (n : ℝ) * (μ ℓ : ℝ) + (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
            push_cast [scaleInterval]; ring
          linarith [(abs_lt.mp herr).2]
        have hlo_le_hi : (scaleInterval μ (-1) n ℓ : ℝ) ≤ (scaleInterval μ 1 n ℓ : ℝ) := by
          push_cast [scaleInterval]
          have : 0 ≤ (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by positivity
          linarith
        have hk_le_lo : (k : ℚ) ≤ scaleInterval μ (-1) n ℓ := by
          exact_mod_cast (le_trans (Nat.cast_nonneg k) hlo_gt.le |> fun _ ↦ hlo_gt.le)
        have hlo_eq : Nat.floor (scaleInterval μ (-1) n ℓ) = k :=
          (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hk_le_lo)).mpr
            ⟨hk_le_lo, by exact_mod_cast (hlo_le_hi.trans_lt hhi_lt)⟩
        have hk_le_hi : (k : ℚ) ≤ scaleInterval μ 1 n ℓ := by
          exact_mod_cast (hlo_gt.le.trans hlo_le_hi)
        have hhi_eq : Nat.floor (scaleInterval μ 1 n ℓ) = k :=
          (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hk_le_hi)).mpr
            ⟨hk_le_hi, by exact_mod_cast hhi_lt⟩
        exact ⟨ℓ, hlo_eq.trans hhi_eq.symm⟩
    have hcomp : Computable (fun n : ℕ ↦
        Nat.floor (scaleInterval μ (-1) n (Nat.find (hfind_ex n)))) :=
      computable_rat_natFloor.comp
        (hlo_comp.comp Computable.id (Computable.find hpred hfind_ex))
    refine hcomp.of_eq fun n ↦ ?_
    let ℓ := Nat.find (hfind_ex n)
    have heq : Nat.floor (scaleInterval μ (-1) n ℓ) = Nat.floor (scaleInterval μ 1 n ℓ) :=
      Nat.find_spec (hfind_ex n)
    have herr : |(n : ℝ) * (μ ℓ : ℝ) - x * (n : ℝ)| ≤ (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      rw [show (n : ℝ) * (μ ℓ : ℝ) - x * (n : ℝ) = (n : ℝ) * ((μ ℓ : ℝ) - x) by ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left (hμ_bnd ℓ).le (Nat.cast_nonneg n)
    have hlo_le : (scaleInterval μ (-1) n ℓ : ℝ) ≤ x * (n : ℝ) := by
      have h2 : ((scaleInterval μ (-1) n ℓ : ℝ)) =
          (n : ℝ) * (μ ℓ : ℝ) - (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        push_cast [scaleInterval]; ring
      linarith [(abs_le.mp herr).2]
    have hle_hi : x * (n : ℝ) ≤ (scaleInterval μ 1 n ℓ : ℝ) := by
      have h2 : ((scaleInterval μ 1 n ℓ : ℝ)) =
          (n : ℝ) * (μ ℓ : ℝ) + (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        push_cast [scaleInterval]; ring
      linarith [(abs_le.mp herr).1]
    symm
    refine (Nat.floor_eq_iff (mul_nonneg hx0 (Nat.cast_nonneg n))).mpr ⟨?_, ?_⟩
    · by_cases hlo0 : 0 ≤ scaleInterval μ (-1) n ℓ
      · have hfl : (Nat.floor (scaleInterval μ (-1) n ℓ) : ℝ) ≤
            (scaleInterval μ (-1) n ℓ : ℝ) := by exact_mod_cast Nat.floor_le hlo0
        exact hfl.trans hlo_le
      · rw [Nat.floor_of_nonpos (le_of_not_ge hlo0), Nat.cast_zero]
        exact mul_nonneg hx0 (Nat.cast_nonneg n)
    · have hlt_hi : (scaleInterval μ 1 n ℓ : ℝ) <
          (Nat.floor (scaleInterval μ 1 n ℓ) : ℝ) + 1 := by
        exact_mod_cast Nat.lt_floor_add_one (scaleInterval μ 1 n ℓ)
      rw [← heq] at hlt_hi
      exact hle_hi.trans_lt hlt_hi

/-- If `x ≥ 0` is a computable real, then `n ↦ ⌈x * n⌉₊` is computable. -/
theorem computable_natCeil_mul {x : ℝ} (hx : cauchyRepReal.IsComputablePoint x)
    (hx0 : 0 ≤ x) : Computable (fun n : ℕ ↦ Nat.ceil (x * (n : ℝ))) := by
  by_cases hrat : ∃ q : ℚ, x = q
  · obtain ⟨q, rfl⟩ := hrat
    have hcomp : Computable (fun n : ℕ ↦ Nat.ceil (q * (n : ℚ))) :=
      computable_rat_natCeil.comp
        (computable_rat_mul.comp (Computable.const q) computable_rat_ofNat)
    refine hcomp.of_eq fun n ↦ ?_
    have heq : ((q * (n : ℚ) : ℚ) : ℝ) = (q : ℝ) * (n : ℝ) := by push_cast; rfl
    rw [← heq]
    by_cases h0 : q * (n : ℚ) ≤ 0
    · rw [Nat.ceil_eq_zero.mpr h0, Nat.ceil_eq_zero.mpr (by exact_mod_cast h0)]
    · have hpos : 0 < q * (n : ℚ) := lt_of_not_ge h0
      have hne : Nat.ceil (q * (n : ℚ)) ≠ 0 := by
        intro hz
        rw [Nat.ceil_eq_zero] at hz
        linarith
      symm
      refine (Nat.ceil_eq_iff hne).mpr ?_
      have hpair := (Nat.ceil_eq_iff hne).mp rfl
      exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩
  · push Not at hrat
    obtain ⟨μ, hμ_comp, _, hμ_bnd⟩ :=
      isOracleComputableReal_iff.mp
        (isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mpr hx)
    have hlo_comp : Computable₂ (scaleInterval μ (-1)) := computable₂_scaleInterval hμ_comp (-1)
    have hhi_comp : Computable₂ (scaleInterval μ 1) := computable₂_scaleInterval hμ_comp 1
    have hpred : ComputablePred fun p : ℕ × ℕ ↦
        Nat.ceil (scaleInterval μ (-1) p.1 p.2) = Nat.ceil (scaleInterval μ 1 p.1 p.2) :=
      ComputablePred.computable_of_manyOneReducible
        ⟨fun p ↦ (Nat.ceil (scaleInterval μ (-1) p.1 p.2),
            Nat.ceil (scaleInterval μ 1 p.1 p.2)),
          (computable_rat_natCeil.comp hlo_comp).pair
            (computable_rat_natCeil.comp hhi_comp),
          fun _ ↦ Iff.rfl⟩
        Primrec.eq.computablePred
    have hfind_ex : ∀ n : ℕ, ∃ ℓ : ℕ,
        Nat.ceil (scaleInterval μ (-1) n ℓ) = Nat.ceil (scaleInterval μ 1 n ℓ) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · exact ⟨0, by simp [scaleInterval]⟩
      · have hnot_int : ∀ m : ℕ, x * (n : ℝ) ≠ (m : ℝ) := by
          intro m heq
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          apply hrat ((m : ℚ) / (n : ℚ))
          push_cast
          exact (eq_div_iff hn0).mpr heq
        let k : ℕ := Nat.floor (x * (n : ℝ))
        have hk_lt : (k : ℝ) < x * (n : ℝ) :=
          lt_of_le_of_ne (Nat.floor_le (mul_nonneg hx0 (Nat.cast_nonneg n))) (hnot_int k).symm
        have hk1_lt : x * (n : ℝ) < (k + 1 : ℝ) := by
          simpa using Nat.lt_floor_add_one (x * (n : ℝ))
        let δ : ℝ := min (x * (n : ℝ) - k) ((k + 1 : ℝ) - x * (n : ℝ))
        have hδ : 0 < δ := lt_min (sub_pos.mpr hk_lt) (sub_pos.mpr hk1_lt)
        have hpow0 : Filter.Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) ^ (-(ℓ : ℤ))) Filter.atTop (nhds 0) := by
          rw [show (fun ℓ : ℕ ↦ (2 : ℝ) ^ (-(ℓ : ℤ))) = fun ℓ : ℕ ↦ (1 / 2 : ℝ) ^ ℓ by
            funext ℓ; rw [zpow_neg, zpow_natCast, one_div, inv_pow]]
          exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        have hlim : Filter.Tendsto (fun ℓ : ℕ ↦ 2 * (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)))
            Filter.atTop (nhds 0) := by
          simpa using hpow0.const_mul (2 * (n : ℝ))
        obtain ⟨ℓ, hℓ⟩ := (hlim.eventually (eventually_lt_nhds hδ)).exists
        have herr : |(n : ℝ) * (μ ℓ : ℝ) - x * (n : ℝ)| < (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
          rw [show (n : ℝ) * (μ ℓ : ℝ) - x * (n : ℝ) = (n : ℝ) * ((μ ℓ : ℝ) - x) by ring,
            abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
          exact mul_lt_mul_of_pos_left (hμ_bnd ℓ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        have hlo_gt : (k : ℝ) < (scaleInterval μ (-1) n ℓ : ℝ) := by
          have h1 : δ ≤ x * (n : ℝ) - k := min_le_left _ _
          have h2 : ((scaleInterval μ (-1) n ℓ : ℝ)) =
              (n : ℝ) * (μ ℓ : ℝ) - (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
            push_cast [scaleInterval]; ring
          linarith [(abs_lt.mp herr).1]
        have hhi_lt : (scaleInterval μ 1 n ℓ : ℝ) < (k + 1 : ℝ) := by
          have h1 : δ ≤ (k + 1 : ℝ) - x * (n : ℝ) := min_le_right _ _
          have h2 : ((scaleInterval μ 1 n ℓ : ℝ)) =
              (n : ℝ) * (μ ℓ : ℝ) + (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
            push_cast [scaleInterval]; ring
          linarith [(abs_lt.mp herr).2]
        have hlo_le_hi : (scaleInterval μ (-1) n ℓ : ℝ) ≤ (scaleInterval μ 1 n ℓ : ℝ) := by
          push_cast [scaleInterval]
          have : 0 ≤ (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by positivity
          linarith
        have hc1 : Nat.ceil (scaleInterval μ (-1) n ℓ) = k + 1 :=
          (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
            ⟨by exact_mod_cast (by simpa using hlo_gt),
              by exact_mod_cast (hlo_le_hi.trans hhi_lt.le)⟩
        have hc2 : Nat.ceil (scaleInterval μ 1 n ℓ) = k + 1 :=
          (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
            ⟨by exact_mod_cast (by simpa using hlo_gt.trans_le hlo_le_hi),
              by exact_mod_cast hhi_lt.le⟩
        exact ⟨ℓ, hc1.trans hc2.symm⟩
    have hcomp : Computable (fun n : ℕ ↦
        Nat.ceil (scaleInterval μ (-1) n (Nat.find (hfind_ex n)))) :=
      computable_rat_natCeil.comp
        (hlo_comp.comp Computable.id (Computable.find hpred hfind_ex))
    refine hcomp.of_eq fun n ↦ ?_
    let ℓ := Nat.find (hfind_ex n)
    have heq : Nat.ceil (scaleInterval μ (-1) n ℓ) = Nat.ceil (scaleInterval μ 1 n ℓ) :=
      Nat.find_spec (hfind_ex n)
    have herr : |(n : ℝ) * (μ ℓ : ℝ) - x * (n : ℝ)| ≤ (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      rw [show (n : ℝ) * (μ ℓ : ℝ) - x * (n : ℝ) = (n : ℝ) * ((μ ℓ : ℝ) - x) by ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left (hμ_bnd ℓ).le (Nat.cast_nonneg n)
    have hlo_le : (scaleInterval μ (-1) n ℓ : ℝ) ≤ x * (n : ℝ) := by
      have h2 : ((scaleInterval μ (-1) n ℓ : ℝ)) =
          (n : ℝ) * (μ ℓ : ℝ) - (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        push_cast [scaleInterval]; ring
      linarith [(abs_le.mp herr).2]
    have hle_hi : x * (n : ℝ) ≤ (scaleInterval μ 1 n ℓ : ℝ) := by
      have h2 : ((scaleInterval μ 1 n ℓ : ℝ)) =
          (n : ℝ) * (μ ℓ : ℝ) + (n : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        push_cast [scaleInterval]; ring
      linarith [(abs_le.mp herr).1]
    rcases eq_or_ne (Nat.ceil (scaleInterval μ (-1) n ℓ)) 0 with hc0 | hc0
    · rw [hc0]
      symm
      rw [Nat.ceil_eq_zero]
      have hhi0 : scaleInterval μ 1 n ℓ ≤ 0 := Nat.ceil_eq_zero.mp (hc0 ▸ heq.symm)
      exact hle_hi.trans (by exact_mod_cast hhi0)
    · symm
      refine (Nat.ceil_eq_iff hc0).mpr ⟨?_, ?_⟩
      · have hpair := ((Nat.ceil_eq_iff hc0).mp rfl).1
        have h1 : (((Nat.ceil (scaleInterval μ (-1) n ℓ) - 1 : ℕ) : ℝ)) <
            (scaleInterval μ (-1) n ℓ : ℝ) := by exact_mod_cast hpair
        exact h1.trans_le hlo_le
      · have h2 : (scaleInterval μ 1 n ℓ : ℝ) ≤ (Nat.ceil (scaleInterval μ 1 n ℓ) : ℝ) := by
          exact_mod_cast (Nat.le_ceil (scaleInterval μ 1 n ℓ))
        rw [← heq] at h2
        exact hle_hi.trans h2

/-- Given a computable real `x > 0` and integer shift `b : ℕ`, `C(n | ⌈x * n⌉₊ + b) = O(1)`. -/
theorem plainComplexityNatCond_ceil_mul_add_le {x : ℝ}
    (hx : cauchyRepReal.IsComputablePoint x) (hx0 : 0 < x) (b : ℕ) :
    ∃ c : ℕ, ∀ n : ℕ,
      plainComplexityNatCond n (natAsString (Nat.ceil (x * (n : ℝ)) + b)) ≤ c := by
  let g (n : ℕ) : ℕ := Nat.ceil (x * (n : ℝ)) + b
  have hg : Computable g :=
    Primrec.nat_add.to_comp.comp (computable_natCeil_mul hx hx0.le) (Computable.const b)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / x)
  have hKpos : 0 < K := by
    have : (0 : ℝ) < 1 / x := by positivity
    exact_mod_cast this.trans hK
  have hKx : 1 < (K : ℝ) * x := by
    have := mul_lt_mul_of_pos_right hK hx0
    rwa [one_div_mul_cancel hx0.ne'] at this
  have hfind_ex : ∀ m : ℕ, ∃ t : ℕ, m < g t := by
    intro m
    obtain ⟨T, hT⟩ := exists_nat_gt ((m : ℝ) / x)
    refine ⟨T + 1, ?_⟩
    have h1 : (m : ℝ) < x * (T : ℝ) := by
      have := (div_lt_iff₀ hx0).mp hT
      linarith
    have h2 : x * (T : ℝ) < x * ((T + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 : x * ((T + 1 : ℕ) : ℝ) ≤ (Nat.ceil (x * ((T + 1 : ℕ) : ℝ)) : ℝ) := Nat.le_ceil _
    have h4 : m < Nat.ceil (x * ((T + 1 : ℕ) : ℝ)) := by
      exact_mod_cast h1.trans (h2.trans_le h3)
    dsimp only [g]; omega
  have hpred : ComputablePred fun p : ℕ × ℕ ↦ p.1 < g p.2 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, Computable.fst.pair (hg.comp Computable.snd), fun _ ↦ Iff.rfl⟩
      Primrec.nat_lt.computablePred
  let nextG (m : ℕ) : ℕ := Nat.find (hfind_ex m)
  have hnextG : Computable nextG := Computable.find hpred hfind_ex
  let M : List Bool → List Bool →. List Bool := fun p y ↦
    Part.some (natAsString (nextG y.length - ofBits p))
  have hM : IsPlainMachine M := by
    have htot : Computable₂ (fun (p y : List Bool) ↦
        natAsString (nextG y.length - ofBits p)) :=
      (computable_natAsString.comp
        (Primrec.nat_sub.to_comp.comp
          (hnextG.comp (Primrec.list_length.to_comp.comp Computable.snd))
          (primrec_ofBits.to_comp.comp Computable.fst))).to₂
    exact isPlainMachine_iff.mpr htot
  obtain ⟨cM, hcM⟩ := plainComplexityCond_le_of_isPlainMachine hM
  let width := Nat.clog 2 (K + 2)
  refine ⟨width + cM, fun n ↦ ?_⟩
  let s₀ : ℕ := nextG (natAsString (g n)).length
  have hs₀_gt : g n < g s₀ := by
    simpa [s₀, nextG, length_natAsString] using Nat.find_spec (hfind_ex (natAsString (g n)).length)
  have hn_lt : n < s₀ := by
    by_contra hge
    push Not at hge
    have hmon : g s₀ ≤ g n := by
      have hR : x * (s₀ : ℝ) ≤ x * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hge) hx0.le
      have hc : Nat.ceil (x * (s₀ : ℝ)) ≤ Nat.ceil (x * (n : ℝ)) := Nat.ceil_mono hR
      dsimp only [g]; omega
    omega
  have hdiff_lt : s₀ - n < K + 2 := by
    by_contra hge
    push Not at hge
    have hs₀_pos : 0 < s₀ := by omega
    have hnK : n + K ≤ s₀ - 1 := by omega
    have hxt : x * (n : ℝ) + 1 < x * ((s₀ - 1 : ℕ) : ℝ) := by
      have hR : x * ((n + K : ℕ) : ℝ) ≤ x * ((s₀ - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hnK) hx0.le
      push_cast at hR
      linarith [hKx]
    have hceil_lt : Nat.ceil (x * (n : ℝ)) < Nat.ceil (x * ((s₀ - 1 : ℕ) : ℝ)) := by
      have h1 : (Nat.ceil (x * (n : ℝ)) : ℝ) < x * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hx0.le (Nat.cast_nonneg n))
      have h2 : x * ((s₀ - 1 : ℕ) : ℝ) ≤ (Nat.ceil (x * ((s₀ - 1 : ℕ) : ℝ)) : ℝ) :=
        Nat.le_ceil _
      exact_mod_cast h1.trans (hxt.trans_le h2)
    have hlt_prev : (natAsString (g n)).length < g (s₀ - 1) := by
      rw [length_natAsString]
      dsimp only [g]
      omega
    exact Nat.find_min (hfind_ex (natAsString (g n)).length) (show s₀ - 1 < s₀ by omega) hlt_prev
  have hpow_lt : s₀ - n < 2 ^ width := hdiff_lt.trans_le (Nat.le_pow_clog (by decide) (K + 2))
  let p : List Bool := padBits width (s₀ - n)
  have hpmem : natAsString n ∈ M p (natAsString (g n)) := by
    simp only [M, Part.mem_some_iff, p, ofBits_padBits_of_lt hpow_lt]
    congr 1
    change n = s₀ - (s₀ - n)
    omega
  have hle := hcM p (natAsString n) (natAsString (g n)) hpmem
  rw [plainComplexityNatCond_def]
  have hplen : p.length = width := length_padBits width (s₀ - n)
  change plainComplexityCond (natAsString n) (natAsString (g n)) ≤ width + cM
  omega

/-- For any computable `α > 0` and additive shift `b : ℕ`, if `(U_n)_{n ≥ 1}` is a sequence of
uniformly c.e. finite sets satisfying `|U_n| ≤ 2 ^ (α * n + b)`, then there exists `c` such that
`C(σ) ≤ α * n + b + c` for all `n ≥ 1` and `σ ∈ U_n`. -/
theorem cor_seq_ceC_add {α : ℝ} (hα : cauchyRepReal.IsComputablePoint α) (hα0 : 0 < α)
    (b : ℕ) {U : ℕ → Set (List Bool)}
    (hRE : REPred (fun p : ℕ × List Bool ↦ p.2 ∈ U p.1))
    (hfin : ∀ n ≥ 1, (U n).Finite)
    (hcard : ∀ n ≥ 1, (Nat.card (U n) : ℝ) ≤ (2 : ℝ) ^ (α * (n : ℝ) + (b : ℝ))) :
    ∃ c : ℕ, ∀ n ≥ 1, ∀ σ ∈ U n, (plainComplexity σ : ℝ) ≤ α * (n : ℝ) + (b : ℝ) + (c : ℝ) := by
  let k (n : ℕ) : ℕ := Nat.ceil (α * (n : ℝ)) + b
  have hk_card : ∀ n ≥ 1, Nat.card (U n) ≤ 2 ^ k n := by
    intro n hn
    have h1 : (Nat.card (U n) : ℝ) ≤ (2 : ℝ) ^ (α * (n : ℝ) + (b : ℝ)) := hcard n hn
    have h2 : (2 : ℝ) ^ (α * (n : ℝ) + (b : ℝ)) ≤ (2 : ℝ) ^ ((k n : ℕ) : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hceil : α * (n : ℝ) ≤ (Nat.ceil (α * (n : ℝ)) : ℝ) := Nat.le_ceil _
      push_cast [k]
      linarith
    rw [Real.rpow_natCast] at h2
    exact_mod_cast h1.trans h2
  obtain ⟨c₁, hc₁⟩ := (prop_small_ce_sets hRE hfin hk_card).1
  obtain ⟨c₂, hc₂⟩ := plainComplexityNatCond_ceil_mul_add_le hα hα0 b
  refine ⟨c₁ + 2 * c₂ + 1, fun n hn σ hσ ↦ ?_⟩
  have hC : plainComplexity σ ≤ k n + 2 * plainComplexityNatCond n (natAsString (k n)) + c₁ :=
    hc₁ n hn σ hσ
  have hcond : plainComplexityNatCond n (natAsString (k n)) ≤ c₂ := hc₂ n
  have hceil_lt : (Nat.ceil (α * (n : ℝ)) : ℝ) < α * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hα0.le (Nat.cast_nonneg n))
  have hCR : (plainComplexity σ : ℝ) ≤ (k n : ℝ) + 2 * (c₂ : ℝ) + (c₁ : ℝ) := by
    exact_mod_cast (show plainComplexity σ ≤ k n + 2 * c₂ + c₁ by omega)
  push_cast [k] at hCR ⊢
  linarith

/-- For any computable `α > 0`, if `(U_n)_{n ≥ 1}` is a sequence of uniformly c.e. finite sets
with `|U_n| ≤ 2 ^ (α * n)`, then there exists `c` such that `C(σ) ≤ α * n + c` for all `n ≥ 1`
and `σ ∈ U_n`. -/
theorem cor_seq_ceC {α : ℝ} (hα : cauchyRepReal.IsComputablePoint α) (hα0 : 0 < α)
    {U : ℕ → Set (List Bool)}
    (hRE : REPred (fun p : ℕ × List Bool ↦ p.2 ∈ U p.1))
    (hfin : ∀ n ≥ 1, (U n).Finite)
    (hcard : ∀ n ≥ 1, (Nat.card (U n) : ℝ) ≤ (2 : ℝ) ^ (α * (n : ℝ))) :
    ∃ c : ℕ, ∀ n ≥ 1, ∀ σ ∈ U n, (plainComplexity σ : ℝ) ≤ α * (n : ℝ) + (c : ℝ) := by
  simpa only [Nat.cast_zero, add_zero] using
    cor_seq_ceC_add hα hα0 0 hRE hfin (by simpa using hcard)

private def approx2Frac : Fin 4 → ℚ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 19 / 16
  | ⟨2, _⟩ => 7 / 5
  | ⟨3, _⟩ => 27 / 16

private lemma approx2Frac_bounds (j : Fin 4) :
    (2 : ℝ) ^ ((((j : ℕ) : ℝ) - 1 / 2) / 4) < (approx2Frac j : ℝ) ∧
      (approx2Frac j : ℝ) < (2 : ℝ) ^ ((((j : ℕ) : ℝ) + 1 / 2) / 4) := by
  have h8pow : ∀ {r : ℝ} {a b : ℕ}, 0 ≤ r → ((2 : ℝ) ^ a < r ^ 8) → (r ^ 8 < (2 : ℝ) ^ b) →
      (2 : ℝ) ^ ((a : ℝ) / 8) < r ∧ r < (2 : ℝ) ^ ((b : ℝ) / 8) := by
    intro r a b hr hlow hhi
    have hlow' : ((2 : ℝ) ^ ((a : ℝ) / 8)) ^ (8 : ℝ) < r ^ (8 : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_cast
      simpa [div_mul_cancel₀] using hlow
    have hhi' : r ^ (8 : ℝ) < ((2 : ℝ) ^ ((b : ℝ) / 8)) ^ (8 : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_cast
      simpa [div_mul_cancel₀] using hhi
    constructor
    · exact (Real.rpow_lt_rpow_iff (by positivity) hr (by norm_num : (0 : ℝ) < 8)).mp hlow'
    · exact (Real.rpow_lt_rpow_iff hr (by positivity) (by norm_num : (0 : ℝ) < 8)).mp hhi'
  rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> dsimp only [approx2Frac]
  · refine ⟨?_, ?_⟩
    · have hlt : (2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1 / 2) / 4) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      simpa using hlt
    · have hlt : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ ((((0 : ℕ) : ℝ) + 1 / 2) / 4) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      simpa using hlt
  · obtain ⟨h1, h2⟩ :=
      h8pow (r := (19 / 16 : ℝ)) (a := 1) (b := 3) (by norm_num) (by norm_num) (by norm_num)
    have e1 : (((1 : ℕ) : ℝ) - 1 / 2) / 4 = ((1 : ℕ) : ℝ) / 8 := by norm_num
    have e2 : (((1 : ℕ) : ℝ) + 1 / 2) / 4 = ((3 : ℕ) : ℝ) / 8 := by norm_num
    rw [e1, e2]
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · obtain ⟨h1, h2⟩ :=
      h8pow (r := (7 / 5 : ℝ)) (a := 3) (b := 5) (by norm_num) (by norm_num) (by norm_num)
    have e1 : (((2 : ℕ) : ℝ) - 1 / 2) / 4 = ((3 : ℕ) : ℝ) / 8 := by norm_num
    have e2 : (((2 : ℕ) : ℝ) + 1 / 2) / 4 = ((5 : ℕ) : ℝ) / 8 := by norm_num
    rw [e1, e2]
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · obtain ⟨h1, h2⟩ :=
      h8pow (r := (27 / 16 : ℝ)) (a := 5) (b := 7) (by norm_num) (by norm_num) (by norm_num)
    have e1 : (((3 : ℕ) : ℝ) - 1 / 2) / 4 = ((5 : ℕ) : ℝ) / 8 := by norm_num
    have e2 : (((3 : ℕ) : ℝ) + 1 / 2) / 4 = ((7 : ℕ) : ℝ) / 8 := by norm_num
    rw [e1, e2]
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · omega

/-- Given a computable real `a` and integer shift `c : ℤ`, there exists a computable rational
sequence `q : ℕ → ℚ` satisfying `(2 : ℝ) ^ (a * n + c - 1) < q n < (2 : ℝ) ^ (a * n + c)`. -/
theorem exists_computable_rat_two_pow_Ioo {a : ℝ} (ha : cauchyRepReal.IsComputablePoint a)
    (c : ℤ) :
    ∃ q : ℕ → ℚ, Computable q ∧
      ∀ n : ℕ, (2 : ℝ) ^ (a * (n : ℝ) + (c : ℝ) - 1) < (q n : ℝ) ∧
        (q n : ℝ) < (2 : ℝ) ^ (a * (n : ℝ) + (c : ℝ)) := by
  obtain ⟨μ, hμ_comp, _, hμ_bnd⟩ :=
    isOracleComputableReal_iff.mp
      (isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mpr ha)
  have hratFloor : Computable (Int.floor : ℚ → ℤ) := by
    have hpos : Computable (fun r : ℚ ↦ (Nat.floor r : ℤ)) :=
      primrec_int_ofNat.to_comp.comp computable_rat_natFloor
    have hneg : Computable (fun r : ℚ ↦ -(Nat.ceil ((0 : ℚ) - r) : ℤ)) :=
      primrec_int_neg.to_comp.comp
        (primrec_int_ofNat.to_comp.comp (computable_rat_natCeil.comp
          (computable_rat_sub.comp (Computable.const (0 : ℚ)) Computable.id)))
    have hcond : ComputablePred fun r : ℚ ↦ (0 : ℚ) ≤ r :=
      ComputablePred.computable_of_manyOneReducible
        ⟨_, (Computable.const (0 : ℚ)).pair Computable.id, fun _ ↦ Iff.rfl⟩ computablePred_rat_le
    refine (Computable.cond hcond.decide hpos hneg).of_eq fun r ↦ ?_
    by_cases h0 : (0 : ℚ) ≤ r
    · simp only [h0, decide_true, Bool.cond_true]
      exact (Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le h0,
        by exact_mod_cast Nat.lt_floor_add_one r⟩).symm
    · have hr : r < 0 := lt_of_not_ge h0
      simp only [h0, decide_false, Bool.cond_false, zero_sub]
      have hceil_pos : 0 < Nat.ceil (-r) := Nat.ceil_pos.mpr (neg_pos.mpr hr)
      obtain ⟨h1, h2⟩ := (Nat.ceil_eq_iff hceil_pos.ne').mp rfl
      symm
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · have h2Q : -r ≤ (Nat.ceil (-r) : ℚ) := h2
        push_cast; linarith
      · have h1Q : ((Nat.ceil (-r) - 1 : ℕ) : ℚ) < -r := h1
        rw [Nat.cast_sub hceil_pos, Nat.cast_one] at h1Q
        push_cast; linarith
  have hdiv4_comp : Computable (fun m : ℤ ↦ (m / 4 : ℤ)) :=
    (hratFloor.comp
      (computable_rat_div.comp computable_rat_ofInt (Computable.const (4 : ℚ)))).of_eq
      fun m ↦ by
        refine (Int.floor_eq_iff (R := ℚ)).mpr ⟨?_, ?_⟩
        · rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast (show (m / 4) * 4 ≤ m by omega)
        · rw [div_lt_iff₀ (by norm_num)]
          exact_mod_cast (show m < (m / 4 + 1) * 4 by omega)
  have hmod4_comp : Computable (fun m : ℤ ↦ (m % 4).toNat) := by
    have hsub : Computable (fun m : ℤ ↦ m - (m / 4) * 4) :=
      primrec_int_sub.to_comp.comp Computable.id
        (primrec_int_mul.to_comp.comp hdiv4_comp (Computable.const (4 : ℤ)))
    have htoNat : Computable (fun z : ℤ ↦ z.toNat) :=
      (Primrec.sumCasesOn primrec_intEquivNatSumNat Primrec.snd.to₂
        (Primrec.const 0).to₂).to_comp.of_eq fun z ↦ by
        cases z with
        | ofNat n => rfl
        | negSucc n => rfl
    exact (htoNat.comp hsub).of_eq fun m ↦ by
      congr 1
      omega
  let ℓ (n : ℕ) : ℕ := Nat.clog 2 (8 * n + 8)
  have hℓ_comp : Computable ℓ := by
    have h8 : Computable (fun n : ℕ ↦ 8 * n + 8) :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 8) Computable.id)
        (Computable.const 8)
    have hpow2 : Primrec (fun k : ℕ ↦ 2 ^ k) :=
      (Primrec.nat_rec' Primrec.id (Primrec.const 1)
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
        fun k ↦ by
          dsimp only [id_eq]
          induction k with
          | zero => rfl
          | succ k ih =>
            change 2 * (Nat.rec 1 (fun _ IH ↦ 2 * IH) k) = 2 ^ (k + 1)
            rw [ih, pow_succ']
    have hpred : ComputablePred fun p : ℕ × ℕ ↦ p.1 ≤ 2 ^ p.2 :=
      (Primrec.nat_le.comp Primrec.fst (hpow2.comp Primrec.snd)).computablePred
    have hex : ∀ x : ℕ, ∃ k : ℕ, x ≤ 2 ^ k := fun x ↦ ⟨x, Nat.lt_two_pow_self.le⟩
    have hclog : Computable (Nat.clog 2) := (Computable.find hpred hex).of_eq fun x ↦
      (Nat.find_eq_iff (hex x)).mpr ⟨Nat.le_pow_clog (by decide) x, fun k hk ↦
        not_le.mpr ((Nat.lt_clog_iff_pow_lt (by decide)).mp hk)⟩
    exact hclog.comp h8
  let xhat (n : ℕ) : ℚ := (n : ℚ) * μ (ℓ n) + (c : ℚ) - (1 / 2 : ℚ)
  let m (n : ℕ) : ℤ := Int.floor (4 * xhat n)
  let k (n : ℕ) : ℤ := m n / 4
  let j (n : ℕ) : ℕ := (m n % 4).toNat
  let q (n : ℕ) : ℚ := (2 : ℚ) ^ (k n) * approx2Frac ⟨j n % 4, Nat.mod_lt _ (by decide)⟩
  have hq_comp : Computable q := by
    have hxhat : Computable xhat :=
      computable_rat_sub.comp
        (computable_rat_add.comp
          (computable_rat_mul.comp computable_rat_ofNat (hμ_comp.comp hℓ_comp))
          (Computable.const (c : ℚ)))
        (Computable.const (1 / 2 : ℚ))
    have hm : Computable m :=
      hratFloor.comp (computable_rat_mul.comp (Computable.const (4 : ℚ)) hxhat)
    have hk : Computable k := hdiv4_comp.comp hm
    have hj : Computable (fun n ↦ j n % 4) :=
      Primrec.nat_mod.to_comp.comp (hmod4_comp.comp hm) (Computable.const (4 : ℕ))
    have hfrac : Computable (fun n : ℕ ↦ approx2Frac ⟨j n % 4, Nat.mod_lt _ (by decide)⟩) := by
      have h0 : Computable (fun i : ℕ ↦ decide (i = 0)) :=
        (Primrec.eq.comp Primrec.id (Primrec.const (0 : ℕ))).computablePred.decide
      have h1 : Computable (fun i : ℕ ↦ decide (i = 1)) :=
        (Primrec.eq.comp Primrec.id (Primrec.const (1 : ℕ))).computablePred.decide
      have h2 : Computable (fun i : ℕ ↦ decide (i = 2)) :=
        (Primrec.eq.comp Primrec.id (Primrec.const (2 : ℕ))).computablePred.decide
      have hfin : Computable (fun i : ℕ ↦
          cond (decide (i = 0)) (1 : ℚ)
            (cond (decide (i = 1)) (19 / 16 : ℚ)
              (cond (decide (i = 2)) (7 / 5 : ℚ) (27 / 16 : ℚ)))) :=
        Computable.cond h0 (Computable.const (1 : ℚ))
          (Computable.cond h1 (Computable.const (19 / 16 : ℚ))
            (Computable.cond h2 (Computable.const (7 / 5 : ℚ)) (Computable.const (27 / 16 : ℚ))))
      refine (hfin.comp hj).of_eq fun n ↦ ?_
      have hmod4 : j n % 4 < 4 := Nat.mod_lt _ (by decide)
      rcases (by omega : j n % 4 = 0 ∨ j n % 4 = 1 ∨ j n % 4 = 2 ∨ j n % 4 = 3) with
        h | h | h | h <;> simp [h, approx2Frac]
    exact computable_rat_mul.comp
      (computable_rat_zpow.comp (Computable.const (2 : ℚ)) hk) hfrac
  refine ⟨q, hq_comp, fun n ↦ ?_⟩
  have herr_x : |(xhat n : ℝ) - (a * (n : ℝ) + (c : ℝ) - 1 / 2)| < 1 / 8 := by
    have hpow_le : (8 * n + 8 : ℕ) ≤ 2 ^ ℓ n := Nat.le_pow_clog (by decide) (8 * n + 8)
    have hpow_R : (8 : ℝ) * (n : ℝ) + 8 ≤ (2 : ℝ) ^ (ℓ n : ℤ) := by exact_mod_cast hpow_le
    have hμ_err : |(μ (ℓ n) : ℝ) - a| < (2 : ℝ) ^ (-(ℓ n : ℤ)) := hμ_bnd (ℓ n)
    have hmul : (n : ℝ) * |(μ (ℓ n) : ℝ) - a| < 1 / 8 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have h1 : (n : ℝ) * |(μ (ℓ n) : ℝ) - a| < (n : ℝ) * (2 : ℝ) ^ (-(ℓ n : ℤ)) :=
          mul_lt_mul_of_pos_left hμ_err hpos
        have h2 : (n : ℝ) * (2 : ℝ) ^ (-(ℓ n : ℤ)) ≤ (n : ℝ) / ((8 : ℝ) * n + 8) := by
          rw [zpow_neg, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hpow_R
        have h3 : (n : ℝ) / ((8 : ℝ) * n + 8) < 1 / 8 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        exact h1.trans (h2.trans_lt h3)
    have hdiff :
        (xhat n : ℝ) - (a * (n : ℝ) + (c : ℝ) - 1 / 2) = (n : ℝ) * ((μ (ℓ n) : ℝ) - a) := by
      push_cast [xhat]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact hmul
  have hm_bounds : (m n : ℝ) ≤ 4 * (xhat n : ℝ) ∧ 4 * (xhat n : ℝ) < (m n : ℝ) + 1 := by
    constructor
    · exact_mod_cast Int.floor_le (4 * xhat n)
    · exact_mod_cast Int.lt_floor_add_one (4 * xhat n)
  let jf : Fin 4 := ⟨j n % 4, Nat.mod_lt _ (by decide)⟩
  have hmod_nn : 0 ≤ m n % 4 := Int.emod_nonneg _ (by decide)
  have hmod_lt : m n % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  have hj_eq : (jf : ℕ) = (m n % 4).toNat := by
    dsimp only [jf, j]
    exact Nat.mod_eq_of_lt (by omega)
  have hm_decomp : (m n : ℝ) = 4 * (k n : ℝ) + ((jf : ℕ) : ℝ) := by
    have hZ : m n = 4 * (m n / 4) + m n % 4 := by omega
    have hZ' : ((jf : ℕ) : ℤ) = m n % 4 := by
      rw [hj_eq, Int.toNat_of_nonneg hmod_nn]
    have hZ'' : m n = 4 * k n + ((jf : ℕ) : ℤ) := by
      rw [hZ']; exact hZ
    exact_mod_cast hZ''
  have hfb := approx2Frac_bounds jf
  have hqR : (q n : ℝ) = (2 : ℝ) ^ (k n : ℝ) * (approx2Frac jf : ℝ) := by
    push_cast [q, jf]
    rw [Real.rpow_intCast]
  have hexp_pos : (0 : ℝ) < (2 : ℝ) ^ (k n : ℝ) := by positivity
  have hlow_exp : a * (n : ℝ) + (c : ℝ) - 1 < (k n : ℝ) + (((jf : ℕ) : ℝ) - 1 / 2) / 4 := by
    linarith [(abs_lt.mp herr_x).1, hm_bounds.2, hm_decomp]
  have hhi_exp : (k n : ℝ) + (((jf : ℕ) : ℝ) + 1 / 2) / 4 < a * (n : ℝ) + (c : ℝ) := by
    linarith [(abs_lt.mp herr_x).2, hm_bounds.1, hm_decomp]
  constructor
  · calc
      (2 : ℝ) ^ (a * (n : ℝ) + (c : ℝ) - 1)
        < (2 : ℝ) ^ ((k n : ℝ) + (((jf : ℕ) : ℝ) - 1 / 2) / 4) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlow_exp
      _ = (2 : ℝ) ^ (k n : ℝ) * (2 : ℝ) ^ ((((jf : ℕ) : ℝ) - 1 / 2) / 4) :=
          Real.rpow_add (by norm_num) _ _
      _ < (2 : ℝ) ^ (k n : ℝ) * (approx2Frac jf : ℝ) := mul_lt_mul_of_pos_left hfb.1 hexp_pos
      _ = (q n : ℝ) := hqR.symm
  · calc
      (q n : ℝ) = (2 : ℝ) ^ (k n : ℝ) * (approx2Frac jf : ℝ) := hqR
      _ < (2 : ℝ) ^ (k n : ℝ) * (2 : ℝ) ^ ((((jf : ℕ) : ℝ) + 1 / 2) / 4) :=
          mul_lt_mul_of_pos_left hfb.2 hexp_pos
      _ = (2 : ℝ) ^ ((k n : ℝ) + (((jf : ℕ) : ℝ) + 1 / 2) / 4) :=
          (Real.rpow_add (by norm_num) _ _).symm
      _ < (2 : ℝ) ^ (a * (n : ℝ) + (c : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hhi_exp

end RealScaling

end Papers.arxiv_1806_05936

end
