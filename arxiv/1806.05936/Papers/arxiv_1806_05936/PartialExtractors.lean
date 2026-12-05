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

public import Papers.arxiv_1806_05936.PartialDeviation
public import Papers.arxiv_1806_05936.ThresholdComputable

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.ComputableAnalysis.OracleReal

/-!
# Partial Single-Source Kolmogorov Extractors (Section 4)

This module brings together Section 4 of `arXiv:1806.05936v1` by importing
`Papers.arxiv_1806_05936.PartialDeviation` (which re-exports Lemma 4.1 from
`Papers.arxiv_1806_05936.PartialPeeling` and proves Theorem 4.2, Corollary 4.3, and
`EXTp 1 = EXT 1`) and `Papers.arxiv_1806_05936.ThresholdComputable` (Theorem 4.4), and proves
Theorem 4.5 (`thm:threshold-not-computable`) together with computability equivalence along the
threshold curve:

- `Papers.arxiv_1806_05936.computable_iff_computable_thresholdRatio`: on
  `β = thresholdRatio k α` for `k ≥ 2` and `α ∈ (0, 1)`, `α` is computable iff `β` is computable.
- `Papers.arxiv_1806_05936.thm_threshold_not_computable`: Theorem 4.5
  (`thm:threshold-not-computable`), showing that for `k ≥ 2` and non-computable `α, β ∈ (0, 1)` on
  the threshold curve, `(α, β) ∉ EXTp k` and `(α, β) ∉ EXT k`.
- `Papers.arxiv_1806_05936.mem_EXTp_threshold_iff_computable`: complete dichotomy at the critical
  threshold `β = thresholdRatio k α` for `k ≥ 2` and `α, β ∈ (0, 1)`:
  `(α, β) ∈ EXTp k ↔ cauchyRepReal.IsComputablePoint α`.

## Source correspondence

- `dimension_extractors_6.tex`, Section 4 (L888–1082), specifically
  Theorem 4.5 (L1074–1082) and the threshold dichotomy
  combining Theorems 4.4 and 4.5.
- Adapted from `arXiv:1806.05936v1`.

## Formalization Notes

See `Papers/arxiv_1806_05936/PartialPeeling.lean`, `Papers/arxiv_1806_05936/PartialDeviation.lean`,
`Papers/arxiv_1806_05936/ThresholdComputable.lean`, and `README.md` `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_1806_05936

open Computability Encodable Denumerable Weihrauch

section NonComputableThreshold

private lemma isComputablePoint_div_pe {x y : ℝ} (hx : cauchyRepReal.IsComputablePoint x)
    (hy : cauchyRepReal.IsComputablePoint y) (hy0 : y ≠ 0) :
    cauchyRepReal.IsComputablePoint (x / y) := by
  have hx' := isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mpr hx
  have hf : IsOracleComputableOn (fun z : ℝ ↦ x / z) {y} :=
    (isOracleComputableOn_const hx' {y}).div (isOracleComputableOn_id {y})
      fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hy0
  exact hf.isComputablePoint_apply rfl hy

private lemma isComputablePoint_natCast_pe (n : ℕ) :
    cauchyRepReal.IsComputablePoint (n : ℝ) := by
  simpa using isComputablePoint_cauchyRepReal_rat (n : ℚ)

/-- On the threshold curve `β = thresholdRatio k α` with `k ≥ 2` and `α ∈ (0, 1)`, `α` is
computable if and only if `β` is computable. -/
theorem computable_iff_computable_thresholdRatio {k : ℕ} {α β : ℝ} (hk : 2 ≤ k)
    (hα0 : 0 < α) (hα1 : α < 1) (heq : β = thresholdRatio k α) :
    cauchyRepReal.IsComputablePoint α ↔ cauchyRepReal.IsComputablePoint β := by
  have hk1 : 1 ≤ k := by omega
  have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := heq ▸ thresholdRatio_mem_Ioo hk1 hα0 hα1
  have hden1_pos : 0 < 1 + ((k : ℝ) - 1) * α := one_add_sub_one_mul_pos hk1 hα0.le
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden2_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * β := by nlinarith [hβ_mem.2]
  have hkC : (k : ℝ) ∈ computableRealSubring :=
    mem_computableRealSubring_iff.mpr (isComputablePoint_natCast_pe k)
  constructor
  · intro hα
    have hαC : α ∈ computableRealSubring := mem_computableRealSubring_iff.mpr hα
    rw [heq, thresholdRatio_def]
    have hnum : cauchyRepReal.IsComputablePoint ((k : ℝ) * α) :=
      mem_computableRealSubring_iff.mp (computableRealSubring.mul_mem hkC hαC)
    have hden : cauchyRepReal.IsComputablePoint (1 + ((k : ℝ) - 1) * α) :=
      mem_computableRealSubring_iff.mp (computableRealSubring.add_mem computableRealSubring.one_mem
        (computableRealSubring.mul_mem
          (computableRealSubring.sub_mem hkC computableRealSubring.one_mem) hαC))
    exact isComputablePoint_div_pe hnum hden hden1_pos.ne'
  · intro hβ
    have hβC : β ∈ computableRealSubring := mem_computableRealSubring_iff.mpr hβ
    have hα_eq : α = β / ((k : ℝ) - ((k : ℝ) - 1) * β) := by
      have h1 : β * (1 + ((k : ℝ) - 1) * α) = (k : ℝ) * α := by
        rw [heq, thresholdRatio_def, div_mul_cancel₀ _ hden1_pos.ne']
      rw [eq_div_iff hden2_pos.ne']
      linarith
    rw [hα_eq]
    have hden : cauchyRepReal.IsComputablePoint ((k : ℝ) - ((k : ℝ) - 1) * β) :=
      mem_computableRealSubring_iff.mp (computableRealSubring.sub_mem hkC
        (computableRealSubring.mul_mem
          (computableRealSubring.sub_mem hkC computableRealSubring.one_mem) hβC))
    exact isComputablePoint_div_pe hβ hden hden2_pos.ne'

/-- Impossibility of partial and total single-source extraction on the threshold curve at
non-computable parameters: for `k ≥ 2` and non-computable `α ∈ (0, 1)` with
`β = thresholdRatio k α`, `(α, β) ∉ EXTp k` and `(α, β) ∉ EXT k`. -/
theorem thm_threshold_not_computable {k : ℕ} {α β : ℝ} (hk : 2 ≤ k)
    (hα0 : 0 < α) (hα1 : α < 1)
    (heq : β = thresholdRatio k α)
    (hnotcomp : ¬cauchyRepReal.IsComputablePoint α) :
    (α, β) ∉ EXTp k ∧ (α, β) ∉ EXT k := by
  suffices hnotp : (α, β) ∉ EXTp k from ⟨hnotp, fun h ↦ hnotp (EXT_subset_EXTp k h)⟩
  intro hmem
  rw [mem_EXTp_iff] at hmem
  rcases hmem with ⟨_, _, _, f, Γ, d, hf, hinj, hΓ, hspec⟩
  have hk1 : 1 ≤ k := by omega
  have hβ0 : 0 < β := heq ▸ (thresholdRatio_mem_Ioo hk1 hα0 hα1).1
  obtain ⟨C, hC⟩ := thm_sqrt_deviation hk1 hα0 hα1 heq.symm.le hf hinj hΓ hspec
  have hden_pos : 0 < 1 + ((k : ℝ) - 1) * α := one_add_sub_one_mul_pos hk1 hα0.le
  have hratio : β / α = (k : ℝ) / (1 + ((k : ℝ) - 1) * α) := by
    rw [heq, thresholdRatio_def]; field_simp [hα0.ne', hden_pos.ne']
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt |C|
  have hC_le_pow : |C| ≤ (2 : ℝ) ^ M₀ := by
    have hnat : (M₀ : ℝ) ≤ (2 : ℝ) ^ M₀ := by exact_mod_cast Nat.lt_two_pow_self.le
    linarith
  let N (m : ℕ) : ℕ := 4 ^ (m + M₀ + 2)
  let q (m : ℕ) : ℚ := (f (N m) : ℚ) / (N m : ℚ)
  have h4pow : Primrec (fun s : ℕ ↦ 4 ^ s) := by
    refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd).to₂).of_eq fun s ↦ ?_
    dsimp only [id_eq]
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ]; ring
  have hN_comp : Computable N :=
    h4pow.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp Computable.id (Computable.const M₀))
        (Computable.const 2))
  have hq_comp : Computable q :=
    computable_rat_div.comp (computable_rat_ofNat.comp (hf.comp hN_comp))
      (computable_rat_ofNat.comp hN_comp)
  let p (m : ℕ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable (q m)
  have hp_comp : Computable p := Computable.encode.comp hq_comp
  have hratio_comp : cauchyRepReal.IsComputablePoint (β / α) := by
    refine Representation.isComputablePoint_iff.mpr ⟨p, hp_comp, ?_⟩
    refine mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_
    rw [show Denumerable.ofNat ℚ (p m) = q m from Denumerable.ofNat_encode (q m)]
    have hN_eq : (N m : ℝ) = ((2 : ℝ) ^ (m + M₀ + 2)) ^ 2 := by
      dsimp only [N]
      push_cast
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have hsqrt_N : Real.sqrt (N m : ℝ) = (2 : ℝ) ^ (m + M₀ + 2) := by
      rw [hN_eq, Real.sqrt_sq (by positivity)]
    have hN_pos : (0 : ℝ) < (N m : ℝ) := by rw [hN_eq]; positivity
    have hCm := hC (N m)
    rw [← hratio] at hCm
    have habs_num : |(β / α) * (N m : ℝ) - (f (N m) : ℝ)| ≤ Real.sqrt (N m : ℝ) + |C| := by
      rw [abs_le]
      have h1 : C ≤ |C| := le_abs_self C
      have h2 : -|C| ≤ C := neg_abs_le C
      have h3 : 0 ≤ Real.sqrt (N m : ℝ) := Real.sqrt_nonneg _
      constructor <;> linarith
    have hdiff : β / α - (q m : ℝ) = ((β / α) * (N m : ℝ) - (f (N m) : ℝ)) / (N m : ℝ) := by
      dsimp only [q]
      push_cast
      field_simp [hN_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hN_pos]
    have hC_le_sqrt : |C| ≤ (2 : ℝ) ^ (m + M₀ + 2) :=
      hC_le_pow.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hnum_le : Real.sqrt (N m : ℝ) + |C| ≤ 2 * (2 : ℝ) ^ (m + M₀ + 2) := by
      rw [hsqrt_N]; linarith
    calc |(β / α) * (N m : ℝ) - (f (N m) : ℝ)| / (N m : ℝ)
        ≤ (2 * (2 : ℝ) ^ (m + M₀ + 2)) / ((2 : ℝ) ^ (m + M₀ + 2)) ^ 2 := by
          rw [← hN_eq]
          exact div_le_div_of_nonneg_right (habs_num.trans hnum_le) hN_pos.le
      _ = (2 : ℝ) ^ (-((m + M₀ + 1 : ℕ) : ℤ)) := by
          rw [sq, mul_div_mul_right _ _ (by positivity),
            zpow_neg, zpow_natCast, div_eq_iff (by positivity)]
          rw [show m + M₀ + 2 = (m + M₀ + 1) + 1 by omega,
            pow_succ (2 : ℝ) (m + M₀ + 1), ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul]
      _ ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
          refine zpow_le_zpow_right₀ (by norm_num) ?_
          push_cast; omega
  have hratio_ne : β / α ≠ 0 := (div_pos hβ0 hα0).ne'
  have hksub_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hα_expr : α = ((k : ℝ) / (β / α) - 1) / ((k : ℝ) - 1) := by
    have h1 : 1 + ((k : ℝ) - 1) * α = (k : ℝ) / (β / α) := by
      rw [hratio, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity)]
    rw [eq_div_iff hksub_ne]
    linarith
  apply hnotcomp
  rw [hα_expr]
  have hkC : (k : ℝ) ∈ computableRealSubring :=
    mem_computableRealSubring_iff.mpr (isComputablePoint_natCast_pe k)
  have hdivC : (k : ℝ) / (β / α) ∈ computableRealSubring :=
    mem_computableRealSubring_iff.mpr
      (isComputablePoint_div_pe (isComputablePoint_natCast_pe k) hratio_comp hratio_ne)
  have hnum : cauchyRepReal.IsComputablePoint ((k : ℝ) / (β / α) - 1) :=
    mem_computableRealSubring_iff.mp
      (computableRealSubring.sub_mem hdivC computableRealSubring.one_mem)
  have hden : cauchyRepReal.IsComputablePoint ((k : ℝ) - 1) :=
    mem_computableRealSubring_iff.mp
      (computableRealSubring.sub_mem hkC computableRealSubring.one_mem)
  exact isComputablePoint_div_pe hnum hden hksub_ne

/-- Complete computability dichotomy on the threshold curve: for `k ≥ 2` and `α, β ∈ (0, 1)`
satisfying `β = thresholdRatio k α`, `(α, β) ∈ EXTp k` if and only if `α` is computable. -/
theorem mem_EXTp_threshold_iff_computable {k : ℕ} {α β : ℝ} (hk : 2 ≤ k)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (heq : β = thresholdRatio k α) :
    (α, β) ∈ EXTp k ↔ cauchyRepReal.IsComputablePoint α := by
  constructor
  · intro hmem
    by_contra hnot
    exact (thm_threshold_not_computable hk hα0 hα1 heq hnot).1 hmem
  · intro hα_comp
    have hβ_comp := (computable_iff_computable_thresholdRatio hk hα0 hα1 heq).mp hα_comp
    exact mem_EXTp_of_threshold_computable (by omega) hα0 hα1 hβ0 hβ1 hα_comp hβ_comp heq

end NonComputableThreshold

end Papers.arxiv_1806_05936

end
