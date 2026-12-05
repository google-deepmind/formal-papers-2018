module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom, Olof Sisask, "Logarithmic
   bounds for Roth's theorem via almost-periodicity", arXiv:1810.12791,
   https://arxiv.org/abs/1810.12791, DOI: https://doi.org/10.19086/da.7884. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_12791.BohrAP

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bohr-Set Density Increments (High-Norm and Deviation)

Formalizes Section 5 (Proposition 5.1 and Lemma 5.3) of Thomas F. Bloom and Olof Sisask,
*"Logarithmic bounds for Roth's theorem via almost-periodicity"* (`arXiv:1810.12791`,
Discrete Analysis 2019:4):

- **High-$L^{2m}$ Bohr density increment (`densityIncrement_bohr_highNorm`)**: if
  $\|\mu_A * 1_A\|_{L^{2m}(B')} \ge 10\alpha$ on a regular sub-Bohr set $B' \le 2 \cdot B$, then
  there is a regular sub-Bohr set $T \le B'$ with $\|1_A * \mu_T\|_\infty \ge 5\alpha$.
- **Deviation to density increment (`deviation_to_densityIncrement`)**: if
  $\mu_A * 1_A * \mu_T * \mu_T(x) \le (1 - 2\lambda^2)\alpha$ for some $x \in B_\tau$ with
  $T \subseteq B_\tau$ and $0 \le \tau \le c \lambda^2 / \max(1, \mathrm{rk}(B))$
  ($\lambda \in [0, 1]$), then $\|1_A * \mu_T\|_\infty \ge (1 + \lambda)\alpha$.

## Main declarations

- `Papers.arxiv_1810_12791.densityIncrement_bohr_highNorm`
- `Papers.arxiv_1810_12791.deviation_to_densityIncrement`

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`, Section 5):
- Proposition 5.1 (lines 359–377): `densityIncrement_bohr_highNorm`.
- Lemma 5.3 (lines 414–435): `deviation_to_densityIncrement`.

## Formalization notes

- In Proposition 5.1 (line 362), inheriting $\min(\rho, 2)$ and $\max(1, d)$ from Theorem 4.7
  replaces $\rho$ by $\min(\rho, 2)$ and $d^3$ by $\max(1, d)^3$, which agrees with
  $\rho \alpha^{C m} / d^3$ whenever $\rho \le 2$ and $d \ge 1$.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1810_12791

/-! ### Section 1: Convolution and Parameter Helpers on Regular Bohr Sets -/

section Helpers

lemma normLP_addConv_one_le_finSupNorm {G : Type*} [AddCommGroup G] [Fintype G]
    (A S : Finset G) (hnegS : ∀ x : G, -x ∈ S ↔ x ∈ S) :
    normLP (addConv (normMeasFn A) (indFn A)) S 1 ≤
      finSupNorm (addConv (indFn A) (normMeasFn S)) := by
  classical
  by_cases hS : S.Nonempty
  · by_cases hA : A.Nonempty
    · have h1 : normLP (addConv (normMeasFn A) (indFn A)) S 1 =
          𝔼 x ∈ S, addConv (normMeasFn A) (indFn A) x := by
        simp only [normLP_def, Real.rpow_one, inv_one, Real.norm_eq_abs]
        exact Finset.expect_congr rfl fun x _ ↦
          abs_of_nonneg (addConv_nonneg (normMeasFn_nonneg A) (indFn_nonneg A) x)
      have h2 : 𝔼 x ∈ S, addConv (normMeasFn A) (indFn A) x =
          addConv (normMeasFn A) (addConv (indFn A) (normMeasFn S)) 0 := by
        rw [Finset.expect_eq_sum_div_card, ← addConv_assoc]
        simp only [addConv_def, normMeasFn_def, zero_sub, div_eq_inv_mul]
        have hneg_ind : ∀ x : G, indFn S (-x) = indFn S x := fun x ↦ by
          by_cases hx : x ∈ S
          · simp [indFn_of_mem hx, indFn_of_mem ((hnegS x).mpr hx)]
          · simp [indFn_of_notMem hx, indFn_of_notMem (fun h ↦ hx ((hnegS x).mp h))]
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [hneg_ind x, indFn_of_mem hx]
          ring
        · intro x _ hx; simp [hneg_ind x, indFn_of_notMem hx]
      have h3 : addConv (normMeasFn A) (addConv (indFn A) (normMeasFn S)) 0 ≤
          finSupNorm (addConv (indFn A) (normMeasFn S)) := by
        calc addConv (normMeasFn A) (addConv (indFn A) (normMeasFn S)) 0
            ≤ ∑ y : G, normMeasFn A y * finSupNorm (addConv (indFn A) (normMeasFn S)) :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
                ((le_abs_self _).trans
                  (norm_apply_le_finSupNorm (addConv (indFn A) (normMeasFn S)) (0 - y)))
                (normMeasFn_nonneg A y)
          _ = finSupNorm (addConv (indFn A) (normMeasFn S)) := by
              rw [← Finset.sum_mul, sum_normMeasFn hA, one_mul]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      have h0 : addConv (normMeasFn A) (indFn A) = 0 := by
        ext x; simp [addConv_def, normMeasFn_def, hA]
      simp [normLP_def, h0, finSupNorm_nonneg]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [normLP_def, hS, finSupNorm_nonneg]

private lemma normLP_addConv_right_le_finSupNorm {G : Type*} [AddCommGroup G] [Fintype G]
    (A T S : Finset G) {p : ℝ} (hp : 0 < p) :
    normLP (addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn T)) S p ≤
      finSupNorm (addConv (indFn A) (normMeasFn T)) := by
  by_cases hS : S.Nonempty
  · refine (normLP_le_finSupNorm _ hS hp).trans (finSupNorm_le _ (finSupNorm_nonneg _) fun x ↦ ?_)
    have hnn : 0 ≤ addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn T) x :=
      addConv_nonneg (addConv_nonneg (normMeasFn_nonneg A) (indFn_nonneg A)) (normMeasFn_nonneg T) x
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, addConv_assoc]
    by_cases hA : A.Nonempty
    · calc addConv (normMeasFn A) (addConv (indFn A) (normMeasFn T)) x
          ≤ ∑ y : G, normMeasFn A y * finSupNorm (addConv (indFn A) (normMeasFn T)) :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans
                (norm_apply_le_finSupNorm (addConv (indFn A) (normMeasFn T)) (x - y)))
              (normMeasFn_nonneg A y)
        _ = finSupNorm (addConv (indFn A) (normMeasFn T)) := by
            rw [← Finset.sum_mul, sum_normMeasFn hA, one_mul]
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      simp [addConv_def, normMeasFn_def, hA, finSupNorm_nonneg]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [normLP_def, hS, Real.zero_rpow (inv_ne_zero hp.ne'), finSupNorm_nonneg]

private lemma card_add_sub_dilateTwo_le {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {B B' : BohrSet G} (hB : B.IsRegular)
    (hB'B : B' ≤ B.dilateTwo hodd) {A : Finset G} (hAB : A ⊆ B.toFinset)
    {α τ : ℝ} (hα : 0 < α) (hA : α * (#B.toFinset : ℝ) ≤ (#A : ℝ))
    (hτ0 : 0 ≤ τ) (hτ_le : 12 * (B.rk : ℝ) * (2 * τ) ≤ 1) :
    (#(by classical exact A + (B'.narrow τ).toFinset) : ℝ) ≤ (2 / α) * (#A : ℝ) := by
  classical
  have hsub1 : A + (B'.narrow τ).toFinset ⊆ B.toFinset + (B.narrow (2 * τ)).toFinset := by
    refine Finset.add_subset_add hAB ?_
    have h1 : (B'.narrow τ).toFinset ⊆ ((B.dilateTwo hodd).narrow τ).toFinset := by
      refine BohrSet.toFinset_mono ⟨(BohrSet.le_iff.mp hB'B).1, ?_⟩
      rw [B'.narrow_radius_of_nonneg hτ0, (B.dilateTwo hodd).narrow_radius_of_nonneg hτ0]
      exact mul_le_mul_of_nonneg_left (BohrSet.le_iff.mp hB'B).2 hτ0
    refine h1.trans fun x hx ↦ ?_
    rw [B.dilateTwo_narrow_eq hodd τ,
      (B.narrow τ).dilateTwo_toFinset_eq_setDilationTwo hodd, mem_setDilationTwo_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [BohrSet.mem_toFinset_iff, BohrSet.narrow_freq,
      B.narrow_radius_of_nonneg hτ0] at hy
    rw [BohrSet.mem_toFinset_iff, BohrSet.narrow_freq,
      B.narrow_radius_of_nonneg (by positivity)]
    intro ψ hψ
    have hpow : ψ ((2 : ℕ) • y) - 1 = (ψ y - 1) * (ψ y + 1) := by
      rw [ψ.map_nsmul_eq_pow]; ring
    have hnorm2 : ‖ψ y + 1‖ ≤ 2 := by
      calc ‖ψ y + 1‖ ≤ ‖ψ y‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = 2 := by rw [ψ.norm_apply, norm_one]; norm_num
    calc ‖ψ ((2 : ℕ) • y) - 1‖ = ‖ψ y - 1‖ * ‖ψ y + 1‖ := by rw [hpow, norm_mul]
      _ ≤ (τ * B.radius) * 2 :=
          mul_le_mul (hy ψ hψ) hnorm2 (norm_nonneg _) (mul_nonneg hτ0 B.radius_nonneg)
      _ = 2 * τ * B.radius := by ring
  have hcard_le : (#(A + (B'.narrow τ).toFinset) : ℝ) ≤ 2 * (#B.toFinset : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub1)).trans
      (by exact_mod_cast hB.card_add_narrow_le_two_mul (by positivity) hτ_le)
  calc (#(A + (B'.narrow τ).toFinset) : ℝ)
      ≤ 2 * (#B.toFinset : ℝ) := hcard_le
    _ = (2 / α) * (α * (#B.toFinset : ℝ)) := by field_simp
    _ ≤ (2 / α) * (#A : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)

private lemma log_factor_le_two_e8 {α ε : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hε : ε = Real.sqrt α / 1000) :
    ε⁻¹ ^ 2 * Real.log (2 / (α / 100)) ^ 2 * Real.log (4 / α) ≤
      2 * 10 ^ 8 * α⁻¹ * Real.log (2 / α) ^ 3 := by
  have hlog_ge : 1 / 2 ≤ Real.log (2 / α) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith)))
  have hlog_pos : 0 < Real.log (2 / α) := by linarith
  have hlog2_le : Real.log 2 ≤ Real.log (2 / α) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith))
  have hlog1 : Real.log (2 / (α / 100)) ≤ 10 * Real.log (2 / α) := by
    have heq : 2 / (α / 100) = 100 * (2 / α) := by field_simp
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
    have h100 : Real.log 100 ≤ 9 * Real.log (2 / α) := by
      have hpow : (100 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
      have hl := Real.log_le_log (by norm_num) hpow
      rw [Real.log_pow] at hl
      calc Real.log 100 ≤ (9 : ℕ) * Real.log 2 := hl
        _ = 9 * Real.log 2 := by norm_num
        _ ≤ 9 * Real.log (2 / α) := by gcongr
    linarith
  have hlog2 : Real.log (4 / α) ≤ 2 * Real.log (2 / α) := by
    have heq : 4 / α = 2 * (2 / α) := by ring
    rw [heq, Real.log_mul two_ne_zero (by positivity)]
    linarith
  have hlog1_nn : 0 ≤ Real.log (2 / (α / 100)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  have hlog2_nn : 0 ≤ Real.log (4 / α) :=
    Real.log_nonneg ((one_le_div hα).mpr (by linarith))
  have heps : ε⁻¹ ^ 2 = 10 ^ 6 * α⁻¹ := by
    rw [hε, inv_div, div_pow, Real.sq_sqrt hα.le]; norm_num; ring
  rw [heps]
  calc 10 ^ 6 * α⁻¹ * Real.log (2 / (α / 100)) ^ 2 * Real.log (4 / α)
      ≤ 10 ^ 6 * α⁻¹ * (10 * Real.log (2 / α)) ^ 2 * (2 * Real.log (2 / α)) := by gcongr
    _ = 2 * 10 ^ 8 * α⁻¹ * Real.log (2 / α) ^ 3 := by ring

lemma poly_inv_alpha_le_rpow {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 / 3) {m : ℕ} (hm : 1 ≤ m)
    {C : ℝ} (hC : 1 ≤ C) :
    (1 / (8 * C)) * α ^ (8 * (m : ℝ)) ≤
      α ^ (2 * (m : ℝ)) / (C * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3) := by
  have hα1 : α ≤ 1 := hα2.trans (by norm_num)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have hm_le_pow : (m : ℝ) ≤ α⁻¹ ^ (2 * (m : ℝ)) := by
    have h2m : (m : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
      have hnat : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      calc (m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        _ = (2 : ℝ) ^ (m : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have h2_le : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have h32_le : (3 / 2 : ℝ) ≤ α⁻¹ :=
      (le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 2) hα).mpr (by linarith)
    calc (m : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := h2m
      _ ≤ ((3 / 2 : ℝ) ^ (2 : ℝ)) ^ (m : ℝ) :=
          Real.rpow_le_rpow zero_le_two h2_le (by positivity)
      _ = (3 / 2 : ℝ) ^ (2 * (m : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num)]
      _ ≤ α⁻¹ ^ (2 * (m : ℝ)) := Real.rpow_le_rpow (by norm_num) h32_le (by positivity)
  have hlog_le : Real.log (2 / α) ≤ 2 * α⁻¹ := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 / α by positivity)
    have h2 : 2 / α = 2 * α⁻¹ := div_eq_mul_inv 2 α
    have h3 : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα1
    linarith
  have hlog_ge : 1 / 2 ≤ Real.log (2 / α) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith)))
  have hlog_pos : 0 < Real.log (2 / α) := by linarith
  have hden_le : C * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3 ≤
      8 * C * α ^ (-(6 * (m : ℝ))) := by
    have hlog_cube : Real.log (2 / α) ^ 3 ≤ 8 * α⁻¹ ^ 3 := by
      calc Real.log (2 / α) ^ 3 ≤ (2 * α⁻¹) ^ 3 :=
            pow_le_pow_left₀ hlog_pos.le hlog_le 3
        _ = 8 * α⁻¹ ^ 3 := by ring
    have hinv_ge1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα1
    have h4_le : α⁻¹ ^ (4 : ℝ) ≤ α⁻¹ ^ (4 * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hinv_ge1 (by linarith)
    calc C * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3
        ≤ C * α⁻¹ ^ (2 * (m : ℝ)) * α⁻¹ * (8 * α⁻¹ ^ 3) := by
          have h1 : 0 ≤ Real.log (2 / α) ^ 3 := pow_nonneg hlog_pos.le 3
          gcongr
      _ = 8 * C * (α⁻¹ ^ (2 * (m : ℝ)) * (α⁻¹ * α⁻¹ ^ 3)) := by ring
      _ = 8 * C * (α⁻¹ ^ (2 * (m : ℝ)) * α⁻¹ ^ (4 : ℝ)) := by
          have : α⁻¹ * α⁻¹ ^ 3 = α⁻¹ ^ (4 : ℝ) := by
            calc α⁻¹ * α⁻¹ ^ 3 = α⁻¹ ^ (4 : ℕ) := by ring
              _ = α⁻¹ ^ (4 : ℝ) := (Real.rpow_natCast α⁻¹ 4).symm
          rw [this]
      _ ≤ 8 * C * (α⁻¹ ^ (2 * (m : ℝ)) * α⁻¹ ^ (4 * (m : ℝ))) := by gcongr
      _ = 8 * C * α⁻¹ ^ (6 * (m : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; ring
      _ = 8 * C * α ^ (-(6 * (m : ℝ))) := by
          rw [Real.inv_rpow hα.le, Real.rpow_neg hα.le]
  rw [show (1 / (8 * C)) * α ^ (8 * (m : ℝ)) = α ^ (8 * (m : ℝ)) / (8 * C) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc α ^ (8 * (m : ℝ)) * (C * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3)
      ≤ α ^ (8 * (m : ℝ)) * (8 * C * α ^ (-(6 * (m : ℝ)))) := by gcongr
    _ = 8 * C * (α ^ (8 * (m : ℝ)) * α ^ (-(6 * (m : ℝ)))) := by ring
    _ = 8 * C * α ^ (2 * (m : ℝ)) := by rw [← Real.rpow_add hα]; congr 2; ring
    _ = α ^ (2 * (m : ℝ)) * (8 * C) := by ring

private lemma delta_rpow_ge {α : ℝ} (hα : 0 < α) (hα_le_tenth : α ≤ 1 / 10)
    {m : ℕ} (hm : 1 ≤ m) :
    α ^ (12 * (m : ℝ)) ≤ ((α / 100) / 2) ^ (2 * m) * (α / 100) := by
  have hα1 : α ≤ 1 := hα_le_tenth.trans (by norm_num)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have hα3_le : α ^ (3 : ℝ) ≤ 1 / 200 := by
    have hα3_nat : α ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hα.le hα_le_tenth 3
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hα3_nat.trans (by norm_num)
  have hpow1 : ((α / 100) / 2) ^ (2 * m) * (α / 100) =
      2 * (α / 200) ^ ((2 * m + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_succ]
    ring
  rw [hpow1]
  have hδ_eq : (α / 200) ^ ((2 * m + 1 : ℕ) : ℝ) =
      (1 / 200 : ℝ) ^ ((2 * m + 1 : ℕ) : ℝ) * α ^ ((2 * m + 1 : ℕ) : ℝ) := by
    rw [Real.div_rpow hα.le (by norm_num), one_div, Real.inv_rpow (by norm_num), ← div_eq_inv_mul]
  have h200_ge : α ^ (9 * (m : ℝ)) ≤ (1 / 200 : ℝ) ^ ((2 * m + 1 : ℕ) : ℝ) := by
    have h1 : α ^ (9 * (m : ℝ)) ≤ α ^ (3 * ((2 * m + 1 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_ge hα hα1 ?_
      push_cast; linarith only [hm1]
    have h2 : α ^ (3 * ((2 * m + 1 : ℕ) : ℝ)) =
        (α ^ (3 : ℝ)) ^ ((2 * m + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_mul hα.le]
    rw [h2] at h1
    exact h1.trans (Real.rpow_le_rpow (by positivity) hα3_le (Nat.cast_nonneg _))
  rw [hδ_eq]
  calc α ^ (12 * (m : ℝ)) = 1 * (α ^ (9 * (m : ℝ)) * α ^ (3 * (m : ℝ))) := by
        rw [← Real.rpow_add hα, one_mul]; congr 2; ring
    _ ≤ 2 * ((1 / 200 : ℝ) ^ ((2 * m + 1 : ℕ) : ℝ) * α ^ ((2 * m + 1 : ℕ) : ℝ)) := by
        refine mul_le_mul one_le_two (mul_le_mul h200_ge
          (Real.rpow_le_rpow_of_exponent_ge hα hα1 (by push_cast; linarith only [hm1]))
          (by positivity) (by positivity)) (by positivity) zero_le_two

private lemma alpha_rpow13_div_log_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    α ^ (13 * (m : ℝ)) ≤ 2 * (α ^ (12 * (m : ℝ)) / Real.log (2 / α)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have hlog_ge : 1 / 2 ≤ Real.log (2 / α) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith)))
  have hlog_pos : 0 < Real.log (2 / α) := by linarith
  have hlog_le : Real.log (2 / α) ≤ 2 * α⁻¹ := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 / α by positivity)
    have h2 : 2 / α = 2 * α⁻¹ := div_eq_mul_inv 2 α
    have h3 : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα1
    linarith only [h1, h2, h3]
  have hα_log : α * Real.log (2 / α) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le hα.le
    have h2 : α * (2 * α⁻¹) = 2 := by rw [mul_left_comm, mul_inv_cancel₀ hα.ne', mul_one]
    linarith only [h1, h2]
  have hαm_le : α ^ (13 * (m : ℝ)) ≤ α ^ (12 * (m : ℝ)) * α := by
    have h1 : α ^ (13 * (m : ℝ)) ≤ α ^ (12 * (m : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_ge hα hα1 (by linarith only [hm1])
    rwa [Real.rpow_add hα, Real.rpow_one] at h1
  rw [← mul_div_assoc, le_div_iff₀ hlog_pos]
  calc α ^ (13 * (m : ℝ)) * Real.log (2 / α)
      ≤ (α ^ (12 * (m : ℝ)) * α) * Real.log (2 / α) :=
        mul_le_mul_of_nonneg_right hαm_le hlog_pos.le
    _ = α ^ (12 * (m : ℝ)) * (α * Real.log (2 / α)) := by ring
    _ ≤ α ^ (12 * (m : ℝ)) * 2 := mul_le_mul_of_nonneg_left hα_log (by positivity)
    _ = 2 * α ^ (12 * (m : ℝ)) := by ring

lemma min_mul_radius_ge {τ ρ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hρ : 0 < ρ) :
    τ * min ρ 2 ≤ min (τ * ρ) 2 := by
  refine le_min ?_ ?_
  · exact mul_le_mul_of_nonneg_left (min_le_left ρ 2) hτ0
  · calc τ * min ρ 2 ≤ 1 * 2 := mul_le_mul hτ1 (min_le_right ρ 2) (by positivity) zero_le_one
      _ = 2 := one_mul 2

private lemma highNorm_radius_bound {c₀ c_r C_d' c_r' d' ρ' d_max τ τ₀ α Tr : ℝ}
    (hc₀ : 0 < c₀) (hc_r : 0 < c_r) (hC_d' : 1 ≤ C_d') (hd'_pos : 0 < d')
    (hρ' : 0 < ρ') (hd_max : 1 ≤ d_max) (hτ_pos : 0 < τ) (hτ_le1 : τ ≤ 1)
    (hα : 0 < α) (hα_le_tenth : α ≤ 1 / 10)
    (hcr_le : c_r' ≤ c_r * (c₀ / 40) / (8 * C_d'))
    {m : ℕ} (hm : 1 ≤ m)
    (hd'_le : d' ≤ C_d' * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3)
    (hτ_ge_half : τ₀ / 2 ≤ τ)
    (hτ₀_eq : τ₀ = c₀ * ((α / 100) / 2) ^ (2 * m) / (d_max * Real.log (2 / (α / 100))))
    (hTr_ge : c_r * min (τ * ρ') 2 * (α / 100) / (d_max ^ 2 * d') ≤ Tr) :
    c_r' * min ρ' 2 * α ^ (19 * (m : ℝ)) / d_max ^ 3 ≤ Tr := by
  let δ : ℝ := α / 100
  have hα1 : α ≤ 1 := hα_le_tenth.trans (by norm_num)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by dsimp [δ]; linarith only [hα1]
  have hlog_ge : 1 / 2 ≤ Real.log (2 / α) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith only [hα1])))
  have hlog_pos : 0 < Real.log (2 / α) := by linarith only [hlog_ge]
  have hlogδ_pos : 0 < Real.log (2 / δ) :=
    lt_of_lt_of_le hlog_pos (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left zero_le_two hδ_pos (by dsimp [δ]; linarith only [hα])))
  have hmin_ge : τ * min ρ' 2 ≤ min (τ * ρ') 2 := min_mul_radius_ge hτ_pos.le hτ_le1 hρ'
  have hlogδ_le : Real.log (2 / δ) ≤ 10 * Real.log (2 / α) := by
    have heq : 2 / δ = 100 * (2 / α) := by dsimp [δ]; field_simp
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
    have h100 : Real.log 100 ≤ 9 * Real.log (2 / α) := by
      have hl := Real.log_le_log (by norm_num) (show (100 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) by norm_num)
      rw [Real.log_pow, Nat.cast_ofNat] at hl
      have hlog2_le : Real.log 2 ≤ Real.log (2 / α) :=
        Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith only [hα1]))
      exact hl.trans (mul_le_mul_of_nonneg_left hlog2_le (by norm_num))
    exact (add_le_add h100 le_rfl).trans_eq (by ring)
  have hδ_pow_ge : α ^ (12 * (m : ℝ)) ≤ (δ / 2) ^ (2 * m) * δ :=
    delta_rpow_ge hα hα_le_tenth hm
  have hα13_le : α ^ (13 * (m : ℝ)) ≤ 2 * (α ^ (12 * (m : ℝ)) / Real.log (2 / α)) :=
    alpha_rpow13_div_log_le hα hα1 hm
  have hτδ_ge : (c₀ / 40) * α ^ (13 * (m : ℝ)) / d_max ≤ τ * δ := by
    have hτ_low : c₀ * (δ / 2) ^ (2 * m) / (2 * (d_max * Real.log (2 / δ))) ≤ τ := by
      have hτ₀_div : τ₀ / 2 = c₀ * (δ / 2) ^ (2 * m) / (2 * (d_max * Real.log (2 / δ))) := by
        rw [hτ₀_eq]; dsimp only [δ]; ring
      exact hτ₀_div ▸ hτ_ge_half
    calc (c₀ / 40) * α ^ (13 * (m : ℝ)) / d_max
        ≤ (c₀ / 40) * (2 * (α ^ (12 * (m : ℝ)) / Real.log (2 / α))) / d_max := by gcongr
      _ = c₀ * α ^ (12 * (m : ℝ)) / (2 * (d_max * (10 * Real.log (2 / α)))) := by ring
      _ ≤ c₀ * ((δ / 2) ^ (2 * m) * δ) / (2 * (d_max * Real.log (2 / δ))) := by gcongr
      _ = (c₀ * (δ / 2) ^ (2 * m) / (2 * (d_max * Real.log (2 / δ)))) * δ := by ring
      _ ≤ τ * δ := mul_le_mul_of_nonneg_right hτ_low hδ_pos.le
  have hpoly := poly_inv_alpha_le_rpow hα (hα_le_tenth.trans (by norm_num)) hm hC_d'
  have hα13_eq : α ^ (13 * (m : ℝ)) = α ^ (11 * (m : ℝ)) * α ^ (2 * (m : ℝ)) := by
    rw [← Real.rpow_add hα]; congr 2; ring
  have hα19_eq : α ^ (19 * (m : ℝ)) = α ^ (11 * (m : ℝ)) * α ^ (8 * (m : ℝ)) := by
    rw [← Real.rpow_add hα]; congr 2; ring
  have hmin_nn : 0 ≤ min ρ' 2 := le_min hρ'.le zero_le_two
  calc c_r' * min ρ' 2 * α ^ (19 * (m : ℝ)) / d_max ^ 3
      ≤ (c_r * (c₀ / 40) / (8 * C_d')) * min ρ' 2 *
          (α ^ (11 * (m : ℝ)) * α ^ (8 * (m : ℝ))) / d_max ^ 3 := by
        rw [hα19_eq]; gcongr
    _ = c_r * min ρ' 2 *
          ((c₀ / 40) * α ^ (11 * (m : ℝ)) * ((1 / (8 * C_d')) * α ^ (8 * (m : ℝ)))) /
          d_max ^ 3 := by ring
    _ ≤ c_r * min ρ' 2 *
          ((c₀ / 40) * α ^ (11 * (m : ℝ)) *
            (α ^ (2 * (m : ℝ)) / (C_d' * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3))) /
          d_max ^ 3 := by gcongr
    _ = c_r * min ρ' 2 * ((c₀ / 40) * α ^ (13 * (m : ℝ)) / d_max) /
          (d_max ^ 2 * (C_d' * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3)) := by
        rw [hα13_eq]; field_simp
    _ ≤ c_r * min ρ' 2 * (τ * δ) / (d_max ^ 2 * d') := by gcongr
    _ = c_r * (τ * min ρ' 2) * δ / (d_max ^ 2 * d') := by ring
    _ ≤ c_r * min (τ * ρ') 2 * δ / (d_max ^ 2 * d') := by gcongr
    _ ≤ Tr := hTr_ge

lemma eps_rpow_l1_bound {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : M ≤ 5 * α) :
    (Real.sqrt α / 1000) ^ (2 - 1 / (m : ℝ)) * M ^ (1 / (2 * (m : ℝ))) ≤ α / 100 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  let ε : ℝ := Real.sqrt α / 1000
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε2 : ε ^ 2 = α / 10 ^ 6 := by
    dsimp [ε]; rw [div_pow, Real.sq_sqrt hα.le]; norm_num
  have hM_le : M ^ (1 / (2 * (m : ℝ))) ≤ (5 * α) ^ (1 / (2 * (m : ℝ))) :=
    Real.rpow_le_rpow hM0 hM (by positivity)
  have hsplit : ε ^ (2 - 1 / (m : ℝ)) * (5 * α) ^ (1 / (2 * (m : ℝ))) =
      (α / 10 ^ 6) * (5 * 10 ^ 6 : ℝ) ^ (1 / (2 * (m : ℝ))) := by
    have hε_eq : ε ^ (2 - 1 / (m : ℝ)) = ε ^ (2 : ℝ) * (ε ^ (2 : ℝ)) ^ (-(1 / (2 * (m : ℝ)))) := by
      rw [← Real.rpow_mul hε_pos.le, ← Real.rpow_add hε_pos]; congr 1; ring
    have hε2' : ε ^ (2 : ℝ) = α / 10 ^ 6 := by
      rw [← Real.rpow_natCast ε 2] at hε2; exact hε2
    rw [hε_eq, hε2', mul_assoc, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2; field_simp
  have hpow_le : (5 * 10 ^ 6 : ℝ) ^ (1 / (2 * (m : ℝ))) ≤ 10 ^ 4 := by
    have hexp : 1 / (2 * (m : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
    calc (5 * 10 ^ 6 : ℝ) ^ (1 / (2 * (m : ℝ)))
        ≤ (5 * 10 ^ 6 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ ≤ ((10 ^ 4 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)
      _ = 10 ^ 4 := by rw [← Real.rpow_mul (by positivity)]; norm_num
  calc ε ^ (2 - 1 / (m : ℝ)) * M ^ (1 / (2 * (m : ℝ)))
      ≤ ε ^ (2 - 1 / (m : ℝ)) * (5 * α) ^ (1 / (2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg hε_pos.le _)
    _ = (α / 10 ^ 6) * (5 * 10 ^ 6 : ℝ) ^ (1 / (2 * (m : ℝ))) := hsplit
    _ ≤ (α / 10 ^ 6) * 10 ^ 4 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = α / 100 := by ring

private lemma highNorm_sup_bound {G : Type*} [AddCommGroup G] [Fintype G]
    (A T_set B_set : Finset G) {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m)
    (hnorm : 10 * α ≤ normLP (addConv (normMeasFn A) (indFn A)) B_set (2 * m))
    (hl1 : normLP (addConv (normMeasFn A) (indFn A)) B_set 1 < 5 * α)
    (hT_ap : normLP (addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn T_set) -
        addConv (normMeasFn A) (indFn A)) B_set (2 * m) ≤
      (Real.sqrt α / 1000) *
          normLP (fun x ↦ addConv (normMeasFn A) (indFn A) x *
            (1 - addConv (normMeasFn A) (indFn A) x)) B_set m ^ (1 / 2 : ℝ) +
        (Real.sqrt α / 1000) ^ (2 - 1 / (m : ℝ)) *
          normLP (fun x ↦ addConv (normMeasFn A) (indFn A) x *
            (1 - addConv (normMeasFn A) (indFn A) x)) B_set 1 ^ (1 / (2 * (m : ℝ))) +
        α / 100) :
    5 * α ≤ finSupNorm (addConv (indFn A) (normMeasFn T_set)) := by
  set g : G → ℝ := addConv (normMeasFn A) (indFn A)
  set f : G → ℝ := fun x ↦ g x * (1 - g x)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h2m1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by linarith only [hm1]
  have hg_nonneg : ∀ x, 0 ≤ g x := addConv_nonneg (normMeasFn_nonneg A) (indFn_nonneg A)
  have hg_le1 : ∀ x, g x ≤ 1 := addConv_normMeasFn_le_one A A
  have hf_le_g : ∀ x, ‖f x‖ ≤ ‖g x‖ := fun x ↦ by
    have hfx0 : 0 ≤ f x := mul_nonneg (hg_nonneg x) (sub_nonneg.mpr (hg_le1 x))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hfx0, abs_of_nonneg (hg_nonneg x)]
    exact mul_le_of_le_one_right (hg_nonneg x) (by linarith only [hg_nonneg x])
  have hfm_le : normLP f B_set (m : ℝ) ≤ normLP g B_set (2 * m) := by
    have h1 : normLP f B_set (m : ℝ) ≤ normLP g B_set (m : ℝ) := by
      simp only [normLP_def]
      refine Real.rpow_le_rpow
        (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.expect_le_expect fun x _ ↦
          Real.rpow_le_rpow (norm_nonneg _) (hf_le_g x) (by positivity))
        (by positivity)
    have h2 : normLP g B_set (m : ℝ) ≤ normLP g B_set (2 * (m : ℝ)) :=
      normLP_mono g B_set (by positivity : (0 : ℝ) < (m : ℝ)) (by linarith only [hm1])
    have hcast : normLP g B_set (2 * m) = normLP g B_set (2 * (m : ℝ)) := rfl
    rw [hcast]; exact h1.trans h2
  have hf1_le : normLP f B_set 1 ≤ 5 * α := by
    have h1 : normLP f B_set 1 ≤ normLP g B_set 1 := by
      simp only [normLP_def]
      refine Real.rpow_le_rpow
        (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.expect_le_expect fun x _ ↦
          Real.rpow_le_rpow (norm_nonneg _) (hf_le_g x) zero_le_one)
        (inv_nonneg.mpr zero_le_one)
    exact h1.trans hl1.le
  set y : ℝ := normLP g B_set (2 * m) ^ (1 / 2 : ℝ)
  have ht1 : (Real.sqrt α / 1000) * normLP f B_set (m : ℝ) ^ (1 / 2 : ℝ) ≤
      (Real.sqrt α / 1000) * y :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (normLP_nonneg _ _ _) hfm_le (by positivity)) (by positivity)
  have ht2 : (Real.sqrt α / 1000) ^ (2 - 1 / (m : ℝ)) *
      normLP f B_set 1 ^ (1 / (2 * (m : ℝ))) ≤ α / 100 :=
    eps_rpow_l1_bound hα hm (normLP_nonneg _ _ _) hf1_le
  have herr_le : normLP (addConv g (normMeasFn T_set) - g) B_set (2 * m) ≤
      (Real.sqrt α / 1000) * y + α / 50 := by
    change normLP (addConv g (normMeasFn T_set) - g) B_set (2 * m) ≤
      (Real.sqrt α / 1000) * normLP f B_set m ^ (1 / 2 : ℝ) +
        (Real.sqrt α / 1000) ^ (2 - 1 / (m : ℝ)) *
          normLP f B_set 1 ^ (1 / (2 * (m : ℝ))) + α / 100 at hT_ap
    linarith only [hT_ap, ht1, ht2]
  have htri : normLP g B_set (2 * m) ≤
      normLP (addConv g (normMeasFn T_set)) B_set (2 * m) +
        normLP (addConv g (normMeasFn T_set) - g) B_set (2 * m) := by
    have hadd := normLP_add_le (addConv g (normMeasFn T_set))
      (g - addConv g (normMeasFn T_set)) B_set h2m1
    rw [add_sub_cancel] at hadd
    have hrev : normLP (g - addConv g (normMeasFn T_set)) B_set (2 * m) =
        normLP (addConv g (normMeasFn T_set) - g) B_set (2 * m) := by
      simp only [normLP_def, Pi.sub_apply]
      congr 1; refine Finset.expect_congr rfl fun x _ ↦ ?_
      rw [norm_sub_rev]
    linarith only [hadd, hrev]
  have hy0 : 0 ≤ y := Real.rpow_nonneg (normLP_nonneg _ _ _) _
  have hy_sq : y ^ 2 = normLP g B_set (2 * m) := by
    dsimp [y]; rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (normLP_nonneg _ _ _)]
    norm_num
  have hy_ge : 3 * Real.sqrt α ≤ y := by
    have hsq : (3 * Real.sqrt α) ^ 2 ≤ y ^ 2 := by
      rw [hy_sq, mul_pow, Real.sq_sqrt hα.le]
      have h9_10 : (3 : ℝ) ^ 2 * α ≤ 10 * α := by nlinarith [hα]
      exact h9_10.trans hnorm
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg hy0] at habs
  have hquad : 6 * α ≤ normLP g B_set (2 * m) - (Real.sqrt α / 1000) * y := by
    rw [← hy_sq]
    have h1 : 6 * α = (3 * Real.sqrt α) * (2 * Real.sqrt α) := by
      calc 6 * α = 6 * (Real.sqrt α) ^ 2 := by rw [Real.sq_sqrt hα.le]
        _ = (3 * Real.sqrt α) * (2 * Real.sqrt α) := by ring
    have h2 : 2 * Real.sqrt α ≤ y - Real.sqrt α / 1000 := by
      linarith only [hy_ge, Real.sqrt_nonneg α]
    rw [h1]
    calc (3 * Real.sqrt α) * (2 * Real.sqrt α)
        ≤ y * (y - Real.sqrt α / 1000) :=
          mul_le_mul hy_ge h2 (by positivity) (by positivity)
      _ = y ^ 2 - (Real.sqrt α / 1000) * y := by ring
  have hconv_ge : 5 * α ≤ normLP (addConv g (normMeasFn T_set)) B_set (2 * m) := by
    linarith only [htri, herr_le, hquad, hα]
  exact hconv_ge.trans (normLP_addConv_right_le_finSupNorm A T_set B_set h2m_pos)

end Helpers

/-! ### Section 2: High-$L^{2m}$ Bohr Density Increment (Proposition 5.1) -/

section HighNorm

/-- **Proposition 5.1**: Large $L^{2m}(B')$ norm of convolution implies a density increment.
Given an odd-order finite abelian group $G$, a regular Bohr set $B$, a regular sub-Bohr set
$B' \le 2 \cdot B$ of rank $d$ and radius $\rho > 0$, $A \subseteq B$ of relative density
$\ge \alpha > 0$, and $\|\mu_A * 1_A\|_{L^{2m}(B')} \ge 10\alpha$ ($m \ge 1$), there exists a
regular sub-Bohr set $T \le B'$ of rank $\le d + C_d m \alpha^{-1} \log(2/\alpha)^3$ and radius
$\ge c_r \min(\rho, 2) \alpha^{C_e m} / \max(1, d)^3$ such that
$\|1_A * \mu_T\|_\infty \ge 5\alpha$. -/
theorem densityIncrement_bohr_highNorm :
    ∃ C_d > (0 : ℝ), ∃ c_r > (0 : ℝ), ∃ C_e > (0 : ℝ),
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G))
        {B B' : BohrSet G}, B.IsRegular → B' ≤ B.dilateTwo hodd →
        B'.IsRegular → 0 < B'.radius →
        ∀ {A : Finset G}, A ⊆ B.toFinset →
        ∀ {α : ℝ}, 0 < α → α * (#B.toFinset : ℝ) ≤ (#A : ℝ) →
        ∀ {m : ℕ}, 1 ≤ m →
        10 * α ≤ normLP (addConv (normMeasFn A) (indFn A)) B'.toFinset (2 * m) →
        ∃ T : BohrSet G,
          T ≤ B' ∧ T.IsRegular ∧ 0 < T.radius ∧
          (T.rk : ℝ) ≤ (B'.rk : ℝ) + C_d * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3 ∧
          c_r * min B'.radius 2 * α ^ (C_e * (m : ℝ)) / (max 1 (B'.rk : ℝ)) ^ 3 ≤ T.radius ∧
          5 * α ≤ finSupNorm (addConv (indFn A) (normMeasFn T.toFinset)) := by
  obtain ⟨c_τ, hc_τ, C_d, hC_d, c_r, hc_r, hbohr⟩ := almostPeriodicity_bohr_avg
  let c₀ : ℝ := min (c_τ / 2) (1 / 48)
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by norm_num)
  let C_d' : ℝ := max 1 (C_d * (2 * 10 ^ 8 + 4))
  let c_r' : ℝ := min 1 (c_r * (c₀ / 40) / (8 * C_d'))
  refine ⟨C_d', by positivity, c_r', by positivity, 19, by norm_num, ?_⟩
  intro G _ _ hodd B B' hB hB'B hB' hρ' A hAB α hα hA m hm hnorm
  classical
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hApos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (by positivity) hA
  have hAne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hApos)
  have hα1 : α ≤ 1 := by
    have : (#A : ℝ) ≤ (#B.toFinset : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
    nlinarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h2m1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
  have hlog_ge : 1 / 2 ≤ Real.log (2 / α) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith)))
  have hlog_pos : 0 < Real.log (2 / α) := by linarith
  by_cases hl1 : 5 * α ≤ normLP (addConv (normMeasFn A) (indFn A)) B'.toFinset 1
  · refine ⟨B', le_rfl, hB', hρ', ?_, ?_,
      hl1.trans (normLP_addConv_one_le_finSupNorm A B'.toFinset fun x ↦
        ⟨fun hx ↦ by rw [← neg_neg x, ← B'.neg_toFinset, Finset.mem_neg]; exact ⟨-x, hx, rfl⟩,
         fun hx ↦ by rw [← B'.neg_toFinset, Finset.mem_neg]; exact ⟨x, hx, rfl⟩⟩)⟩
    · have : 0 ≤ C_d' * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3 := by positivity
      linarith
    · have hmin_le : min B'.radius 2 ≤ B'.radius := min_le_left _ _
      have hα_pow : α ^ (19 * (m : ℝ)) ≤ 1 := Real.rpow_le_one hα.le hα1 (by positivity)
      have hden_ge1 : 1 ≤ (max 1 (B'.rk : ℝ)) ^ 3 := one_le_pow₀ (le_max_left 1 _)
      have hcr_le1 : c_r' ≤ 1 := min_le_left 1 _
      calc c_r' * min B'.radius 2 * α ^ (19 * (m : ℝ)) / (max 1 (B'.rk : ℝ)) ^ 3
          ≤ 1 * B'.radius * 1 / 1 := by
            refine div_le_div₀ (by positivity) ?_ zero_lt_one hden_ge1
            exact mul_le_mul (mul_le_mul hcr_le1 hmin_le (by positivity) zero_le_one)
              hα_pow (by positivity) (by positivity)
        _ = B'.radius := by ring
  · push Not at hl1
    let g : G → ℝ := addConv (normMeasFn A) (indFn A)
    let f : G → ℝ := fun x ↦ g x * (1 - g x)
    have hg_nonneg : ∀ x, 0 ≤ g x := addConv_nonneg (normMeasFn_nonneg A) (indFn_nonneg A)
    have hg_le1 : ∀ x, g x ≤ 1 := addConv_normMeasFn_le_one A A
    have hα_le_tenth : α ≤ 1 / 10 := by
      have hg_sup : finSupNorm g ≤ 1 := finSupNorm_le g zero_le_one fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]; exact hg_le1 x
      have hlp_le1 : normLP g B'.toFinset (2 * m) ≤ 1 :=
        (normLP_le_finSupNorm g B'.toFinset_nonempty h2m_pos).trans hg_sup
      linarith
    let ε : ℝ := Real.sqrt α / 1000
    let δ : ℝ := α / 100
    have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by
      have : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr hα1
      dsimp [ε]; linarith⟩
    have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by dsimp [δ]; linarith⟩
    let τ₀ : ℝ := c₀ * (δ / 2) ^ (2 * m) / (max 1 (B'.rk : ℝ) * Real.log (2 / δ))
    have hlogδ_ge : 1 / 2 ≤ Real.log (2 / δ) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log zero_lt_two ((le_div_iff₀ hδ_mem.1).mpr (by linarith [hδ_mem.2])))
    have hτ₀_pos : 0 < τ₀ := by dsimp [τ₀]; positivity
    obtain ⟨s, hs, hB'τ_reg⟩ := (B'.narrow τ₀).exists_regular_narrow
    let τ : ℝ := s * τ₀
    have hτ_pos : 0 < τ := mul_pos (by linarith [hs.1]) hτ₀_pos
    have hB'τ_eq : B'.narrow τ = (B'.narrow τ₀).narrow s :=
      (B'.narrow_narrow hτ₀_pos.le (by linarith [hs.1])).symm
    have hB'τ_reg' : (B'.narrow τ).IsRegular := by rwa [hB'τ_eq]
    have hτ_le_τ₀ : τ ≤ τ₀ := (mul_le_mul_of_nonneg_right hs.2 hτ₀_pos.le).trans_eq (one_mul _)
    have hτ_ge_half : τ₀ / 2 ≤ τ :=
      (mul_le_mul_of_nonneg_right hs.1 hτ₀_pos.le).trans_eq' (by ring)
    have hτ_le1 : τ ≤ 1 := by
      have h1 : (δ / 2) ^ (2 * m) ≤ 1 := pow_le_one₀ (by positivity) (by linarith [hδ_mem.2])
      have h2 : (1 : ℝ) ≤ max 1 (B'.rk : ℝ) := le_max_left 1 _
      have h3 : c₀ ≤ 1 / 48 := min_le_right _ _
      refine hτ_le_τ₀.trans ?_
      dsimp [τ₀]
      exact (div_le_one (by positivity)).mpr (by nlinarith)
    have hτ_cond :
        τ ≤ c_τ * (δ / 2) ^ (2 * m) /
          (max 1 (B'.rk : ℝ) * Real.log (2 / (δ * ((#A : ℝ) / (#A : ℝ))))) := by
      rw [div_self hApos.ne', mul_one]
      refine hτ_le_τ₀.trans ?_
      have hc₀_le : c₀ ≤ c_τ := (min_le_left _ _).trans (by linarith)
      dsimp [τ₀]; gcongr
    have hrk_B_le : (B.rk : ℝ) ≤ max 1 (B'.rk : ℝ) := by
      have h1 : B.rk ≤ B'.rk := by
        rw [← B.rk_dilateTwo hodd, BohrSet.rk_def, BohrSet.rk_def]
        exact Finset.card_le_card (BohrSet.le_iff.mp hB'B).1
      exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (le_max_right 1 _)
    have h12dτ : 12 * (B.rk : ℝ) * (2 * τ) ≤ 1 := by
      have h1 : max 1 (B'.rk : ℝ) * τ₀ ≤ c₀ * (δ / 2) ^ (2 * m) / Real.log (2 / δ) := by
        dsimp [τ₀]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hcomm : max 1 (B'.rk : ℝ) * (c₀ * (δ / 2) ^ (2 * m)) * Real.log (2 / δ) =
            c₀ * (δ / 2) ^ (2 * m) * (max 1 (B'.rk : ℝ) * Real.log (2 / δ)) := by ring
        rw [hcomm]
      have h2 : c₀ * (δ / 2) ^ (2 * m) / Real.log (2 / δ) ≤ 1 / 24 := by
        have hδp : (δ / 2) ^ (2 * m) ≤ 1 := pow_le_one₀ (by positivity) (by linarith [hδ_mem.2])
        have hc₀2 : c₀ ≤ 1 / 48 := min_le_right _ _
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      calc 12 * (B.rk : ℝ) * (2 * τ) = 24 * ((B.rk : ℝ) * τ) := by ring
        _ ≤ 24 * (max 1 (B'.rk : ℝ) * τ₀) := by gcongr
        _ ≤ 24 * (1 / 24) := by linarith
        _ = 1 := by norm_num
    let S : Finset G := (B'.narrow τ).toFinset
    have hK_add : (#(A + S) : ℝ) ≤ (2 / α) * (#A : ℝ) :=
      card_add_sub_dilateTwo_le hodd hB hB'B hAB hα hA hτ_pos.le h12dτ
    obtain ⟨T, hT_le, hT_reg, hT_rad, hT_rk, hT_rad_ge, hT_ap⟩ :=
      hbohr hAne hAne (B'.narrow τ).toFinset_nonempty (by rw [div_self hApos.ne'])
        hB' hρ' hε_mem hδ_mem hτ_pos hB'τ_reg' Finset.Subset.rfl hm hτ_cond hK_add
    rw [div_self hApos.ne', mul_one] at hT_rk hT_rad_ge
    rw [Real.sqrt_one, mul_one] at hT_rad_ge
    let d' : ℝ := C_d * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / δ) ^ 2 *
      Real.log (2 * (2 / α)) + Real.log (2 * (#(B'.narrow τ).toFinset : ℝ) / (#S : ℝ)))
    have hS_ratio : 2 * (#(B'.narrow τ).toFinset : ℝ) / (#S : ℝ) = 2 := by
      dsimp [S]
      have hSpos : (0 : ℝ) < (#(B'.narrow τ).toFinset : ℝ) :=
        Nat.cast_pos.mpr (B'.narrow τ).card_toFinset_pos
      field_simp
    have hd'_le : d' ≤ C_d' * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3 := by
      have h2_div : 2 * (2 / α) = 4 / α := by ring
      have hlf := log_factor_le_two_e8 hα hα1 rfl
      have hlog2_le : Real.log 2 ≤ 4 * ((m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3) := by
        have hinv1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα1
        have hlog2 : Real.log 2 ≤ Real.log (2 / α) :=
          Real.log_le_log zero_lt_two ((le_div_iff₀ hα).mpr (by linarith))
        have hsq : (1 / 4 : ℝ) ≤ Real.log (2 / α) ^ 2 := by nlinarith
        have hcube : (1 / 4 : ℝ) * Real.log (2 / α) ≤ Real.log (2 / α) ^ 3 := by
          calc (1 / 4 : ℝ) * Real.log (2 / α) ≤ Real.log (2 / α) ^ 2 * Real.log (2 / α) :=
                mul_le_mul_of_nonneg_right hsq hlog_pos.le
            _ = Real.log (2 / α) ^ 3 := by ring
        calc Real.log 2 ≤ Real.log (2 / α) := hlog2
          _ ≤ 4 * Real.log (2 / α) ^ 3 := by linarith
          _ = 4 * (1 * 1 * Real.log (2 / α) ^ 3) := by ring
          _ ≤ 4 * ((m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3) := by gcongr
      have hCd_le : C_d * (2 * 10 ^ 8 + 4) ≤ C_d' := le_max_right _ _
      have hlogδ_nn : 0 ≤ Real.log (2 / δ) :=
        Real.log_nonneg ((one_le_div hδ_mem.1).mpr (by linarith [hδ_mem.2]))
      have hlog4_nn : 0 ≤ Real.log (4 / α) :=
        Real.log_nonneg ((one_le_div hα).mpr (by linarith))
      dsimp [d', C_d']
      rw [hS_ratio, h2_div]
      calc C_d * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / δ) ^ 2 * Real.log (4 / α) + Real.log 2)
          = C_d * ((m : ℝ) * (ε⁻¹ ^ 2 * Real.log (2 / δ) ^ 2 * Real.log (4 / α)) +
              Real.log 2) := by ring
        _ ≤ C_d * ((m : ℝ) * (2 * 10 ^ 8 * α⁻¹ * Real.log (2 / α) ^ 3) +
              4 * ((m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3)) := by gcongr
        _ = (C_d * (2 * 10 ^ 8 + 4)) * ((m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3) := by ring
        _ ≤ C_d' * ((m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3) :=
            mul_le_mul_of_nonneg_right hCd_le (by positivity)
        _ = C_d' * (m : ℝ) * α⁻¹ * Real.log (2 / α) ^ 3 := by ring
    refine ⟨T, hT_le.trans (B'.narrow_le_self hτ_le1), hT_reg, hT_rad, hT_rk.trans (by linarith),
      ?_, ?_⟩
    · have hlogδ_nn : 0 ≤ Real.log (2 / δ) :=
        Real.log_nonneg ((one_le_div hδ_mem.1).mpr (by linarith [hδ_mem.2]))
      have hlog_2_div_α_nn : 0 ≤ Real.log (2 * (2 / α)) :=
        Real.log_nonneg (by rw [← mul_div_assoc, one_le_div hα]; linarith)
      have hd'_pos : 0 < d' := by
        dsimp [d']; rw [hS_ratio]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hterm_nn : 0 ≤ (m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / δ) ^ 2 * Real.log (2 * (2 / α)) :=
          by positivity
        exact mul_pos hC_d (add_pos_of_nonneg_of_pos hterm_nn hlog2_pos)
      have hC_d'_ge1 : 1 ≤ C_d' := le_max_left 1 _
      exact highNorm_radius_bound (C_d' := C_d') hc₀ hc_r hC_d'_ge1 hd'_pos hρ'
        (le_max_left 1 _) hτ_pos hτ_le1 hα hα_le_tenth (min_le_right _ _) hm hd'_le hτ_ge_half
        rfl (by dsimp [d', S, δ] at hT_rad_ge ⊢; exact hT_rad_ge)
    · exact highNorm_sup_bound A T.toFinset B'.toFinset hα hm hnorm hl1
        (by dsimp [ε, δ, g, f] at hT_ap; exact hT_ap)

end HighNorm

/-! ### Section 3: Deviation to Density Increment (Lemma 5.3) -/

section Deviation

/-- **Lemma 5.3**: If $\mu_A * 1_A * \mu_T * \mu_T(x) \le (1 - 2\lambda^2)\alpha$ for some
$x \in B_\tau$ with $T \subseteq B_\tau$ and
$0 \le \tau \le c_\tau \lambda^2 / \max(1, \mathrm{rk}(B))$,
where $\lambda \in [0, 1]$, then $\|1_A * \mu_T\|_\infty \ge (1 + \lambda)\alpha$. -/
theorem deviation_to_densityIncrement :
    ∃ c_τ > (0 : ℝ),
      ∀ {G : Type*} [AddCommGroup G] [Fintype G]
        {B : BohrSet G}, B.IsRegular →
        ∀ {A T : Finset G}, A ⊆ B.toFinset → T.Nonempty →
        ∀ {α : ℝ}, 0 < α → α * (#B.toFinset : ℝ) ≤ (#A : ℝ) →
        ∀ {lam τ : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ τ →
        τ ≤ c_τ * lam ^ 2 / max 1 (B.rk : ℝ) →
        T ⊆ (B.narrow τ).toFinset →
        ∀ x ∈ (B.narrow τ).toFinset,
          addConv (normMeasFn A)
            (addConv (indFn A) (addConv (normMeasFn T) (normMeasFn T))) x ≤
            (1 - 2 * lam ^ 2) * α →
          (1 + lam) * α ≤ finSupNorm (addConv (indFn A) (normMeasFn T)) := by
  refine ⟨1 / 1536, by norm_num, ?_⟩
  intro G _ _ B hB A T hAB hT α hα hA lam τ hlam hτ0 hτ_le hTB x hx hdev
  classical
  have ⟨hlam0_le, hlam1⟩ := Set.mem_Icc.mp hlam
  rcases eq_or_lt_of_le hlam0_le with rfl | hlam0
  · have hτ_eq0 : τ = 0 := by
      have hτ_nonpos : τ ≤ 0 := hτ_le.trans (by simp)
      exact le_antisymm hτ_nonpos hτ0
    have hT_one : ∀ t ∈ T, ∀ ψ ∈ B.freq, ψ t = 1 := by
      intro t ht ψ hψ
      have hle : ‖ψ t - 1‖ ≤ 0 := by
        simpa [hτ_eq0] using BohrSet.mem_toFinset_iff.mp (hTB ht) ψ hψ
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    have hadd_mem : ∀ a ∈ A, ∀ t ∈ T, a + t ∈ B.toFinset := by
      intro a ha t ht
      rw [BohrSet.mem_toFinset_iff]
      intro ψ hψ
      rw [ψ.map_add_eq_mul, hT_one t ht ψ hψ, mul_one]
      exact BohrSet.mem_toFinset_iff.mp (hAB ha) ψ hψ
    have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
    have hTpos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT.card_pos
    have hsum_eq : ∑ y ∈ B.toFinset, addConv (indFn A) (normMeasFn T) y = (#A : ℝ) := by
      simp only [addConv_def, normMeasFn_def, div_eq_inv_mul]
      rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ A)
        (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [indFn_of_notMem ha])]
      have hinner : ∀ a ∈ A,
          ∑ y ∈ B.toFinset, indFn A a * ((#T : ℝ)⁻¹ * indFn T (y - a)) = 1 := by
        intro a ha
        simp_rw [indFn_of_mem ha, one_mul]
        rw [← Finset.mul_sum]
        have hsub_img : T.image (a + ·) ⊆ B.toFinset := fun z hz ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          exact hadd_mem a ha t ht
        have hbij : ∑ y ∈ B.toFinset, indFn T (y - a) = (#T : ℝ) := by
          rw [← Finset.sum_subset hsub_img (fun y _ hy ↦ by
            have hyT : y - a ∉ T := fun ht ↦
              hy (Finset.mem_image.mpr ⟨y - a, ht, add_sub_cancel a y⟩)
            simp [indFn_of_notMem hyT])]
          rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
          calc ∑ t ∈ T, indFn T (a + t - a) = ∑ _t ∈ T, (1 : ℝ) :=
                Finset.sum_congr rfl fun t ht ↦ by
                  rw [add_sub_cancel_left]; exact indFn_of_mem ht
            _ = (#T : ℝ) := by simp
        rw [hbij, inv_mul_cancel₀ hTpos.ne']
      calc ∑ a ∈ A, ∑ y ∈ B.toFinset, indFn A a * ((#T : ℝ)⁻¹ * indFn T (y - a))
          = ∑ _a ∈ A, (1 : ℝ) := Finset.sum_congr rfl hinner
        _ = (#A : ℝ) := by simp
    have hsum_le : ∑ y ∈ B.toFinset, addConv (indFn A) (normMeasFn T) y ≤
        (#B.toFinset : ℝ) * finSupNorm (addConv (indFn A) (normMeasFn T)) := by
      calc ∑ y ∈ B.toFinset, addConv (indFn A) (normMeasFn T) y
          ≤ ∑ _y ∈ B.toFinset, finSupNorm (addConv (indFn A) (normMeasFn T)) :=
            Finset.sum_le_sum fun y _ ↦ (le_abs_self _).trans
              ((Real.norm_eq_abs _).symm.trans_le (norm_apply_le_finSupNorm _ y))
        _ = (#B.toFinset : ℝ) * finSupNorm (addConv (indFn A) (normMeasFn T)) := by
            simp [nsmul_eq_mul]
    rw [hsum_eq] at hsum_le
    have hle : α ≤ finSupNorm (addConv (indFn A) (normMeasFn T)) :=
      le_of_mul_le_mul_left (by
        linarith : (#B.toFinset : ℝ) * α ≤
          (#B.toFinset : ℝ) * finSupNorm (addConv (indFn A) (normMeasFn T))) hBpos
    simpa only [add_zero, one_mul] using hle
  by_contra! hlt
  have hTpos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hApos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (by positivity) hA
  have hAne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hApos)
  have hAB_card : (#A : ℝ) ≤ (#B.toFinset : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
  have hd_ge1 : (1 : ℝ) ≤ max 1 (B.rk : ℝ) := le_max_left 1 _
  have hrk_le : (B.rk : ℝ) ≤ max 1 (B.rk : ℝ) := le_max_right 1 _
  have hlam_sq1 : lam ^ 2 ≤ 1 := by nlinarith
  have hdτ_bound : 12 * max 1 (B.rk : ℝ) * τ ≤ (1 / 128) * lam ^ 2 := by
    have h1 : τ * max 1 (B.rk : ℝ) ≤ (1 / 1536) * lam ^ 2 :=
      (le_div_iff₀ (by positivity)).mp hτ_le
    linarith
  have h12dτ1 : 12 * (B.rk : ℝ) * τ ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) B.rk]
  have h12d2τ1 : 12 * (B.rk : ℝ) * (2 * τ) ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) B.rk]
  let B₁ : Finset G := (B.narrow (1 + τ)).toFinset
  let F : G → ℝ := fun y ↦ addConv (indFn A) (normMeasFn T) y / ((1 + lam) * α)
  have hF_nonneg : ∀ y, 0 ≤ F y := fun y ↦
    div_nonneg (addConv_nonneg (indFn_nonneg A) (normMeasFn_nonneg T) y) (by positivity)
  have hF_le_ind : ∀ y, F y ≤ indFn B₁ y := by
    intro y
    by_cases hy : y ∈ B₁
    · rw [indFn_of_mem hy]
      refine (div_le_one (by positivity)).mpr ?_
      exact ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        (norm_apply_le_finSupNorm _ y))).trans hlt.le
    · rw [indFn_of_notMem hy]
      have hzero : addConv (indFn A) (normMeasFn T) y = 0 := by
        simp only [addConv_def]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hzA : z ∈ A
        · by_cases hyzT : y - z ∈ T
          · exfalso; apply hy
            have hz1 : z ∈ (B.narrow 1).toFinset := by rw [B.narrow_one]; exact hAB hzA
            have hadd := B.add_narrow_toFinset_subset zero_le_one hτ0
              (Finset.add_mem_add hz1 (hTB hyzT))
            simpa only [add_sub_cancel] using hadd
          · simp [normMeasFn_def, hyzT]
        · simp [indFn_of_notMem hzA]
      simp [F, hzero]
  have hptwise : 2 * addConv F (indFn B₁) x - addConv (indFn B₁) (indFn B₁) x ≤ addConv F F x := by
    have hnonneg : 0 ≤ addConv (fun y ↦ indFn B₁ y - F y) (fun y ↦ indFn B₁ y - F y) x :=
      addConv_nonneg (fun y ↦ sub_nonneg.mpr (hF_le_ind y))
        (fun y ↦ sub_nonneg.mpr (hF_le_ind y)) x
    have hexp : addConv (fun y ↦ indFn B₁ y - F y) (fun y ↦ indFn B₁ y - F y) x =
        addConv (indFn B₁) (indFn B₁) x - 2 * addConv F (indFn B₁) x + addConv F F x := by
      simp only [addConv_def]
      have hcomm : ∑ y : G, indFn B₁ y * F (x - y) = ∑ y : G, F y * indFn B₁ (x - y) := by
        refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
        simp [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]
      calc ∑ y : G, (indFn B₁ y - F y) * (indFn B₁ (x - y) - F (x - y))
          = (∑ y : G, indFn B₁ y * indFn B₁ (x - y)) -
              (∑ y : G, indFn B₁ y * F (x - y)) -
              (∑ y : G, F y * indFn B₁ (x - y)) +
              (∑ y : G, F y * F (x - y)) := by
            simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
            ring
        _ = (∑ y : G, indFn B₁ y * indFn B₁ (x - y)) -
              2 * (∑ y : G, F y * indFn B₁ (x - y)) +
              (∑ y : G, F y * F (x - y)) := by rw [hcomm]; ring
    linarith
  have hF_sum : ∑ y : G, F y = (#A : ℝ) / ((1 + lam) * α) := by
    simp only [F, div_eq_inv_mul, ← Finset.mul_sum]
    have hconv_sum : ∑ y : G, addConv (indFn A) (normMeasFn T) y = (#A : ℝ) := by
      simp only [addConv_def, normMeasFn_def, div_eq_inv_mul]
      rw [Finset.sum_comm]
      have hinner (z : G) : ∑ y : G, indFn A z * ((#T : ℝ)⁻¹ * indFn T (y - z)) = indFn A z := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hsh : ∑ y : G, indFn T (y - z) = (#T : ℝ) :=
          (Fintype.sum_equiv (Equiv.subRight z) _ _ fun _ ↦ rfl).trans (sum_indFn T)
        rw [hsh, inv_mul_cancel₀ hTpos.ne', mul_one]
      simp_rw [hinner, sum_indFn A]
    rw [hconv_sum]
  have hF_B1_zero : addConv F (indFn B₁) 0 = (#A : ℝ) / ((1 + lam) * α) := by
    rw [← hF_sum]
    simp only [addConv_def, zero_sub]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ B₁
    · have hny : -y ∈ B₁ := by
        dsimp only [B₁] at hy ⊢
        rw [← (B.narrow (1 + τ)).neg_toFinset, Finset.mem_neg]
        exact ⟨y, hy, rfl⟩
      simp [indFn_of_mem hny]
    · have hFy0 : F y = 0 := le_antisymm ((hF_le_ind y).trans (by simp [indFn_of_notMem hy]))
        (hF_nonneg y)
      simp [hFy0]
  have hB_sub_B1 : B.toFinset ⊆ B₁ := by
    have h1 : B.toFinset = (B.narrow 1).toFinset := by rw [B.narrow_one]
    dsimp only [B₁]; rw [h1]
    exact BohrSet.toFinset_mono (B := B.narrow (1 + τ)) (B.narrow_mono (by linarith))
  have hdiff_FB1 : |addConv F (indFn B₁) x - addConv F (indFn B₁) 0| ≤
      (1 / 32) * lam ^ 2 * (#B.toFinset : ℝ) := by
    let B₂ : Finset G := (B.narrow (1 + 2 * τ)).toFinset
    have hB1_sub_B2 : B₁ ⊆ B₂ := by
      dsimp only [B₁, B₂]
      exact BohrSet.toFinset_mono (B' := B.narrow (1 + τ)) (B := B.narrow (1 + 2 * τ))
        (B.narrow_mono (by linarith))
    have hshift_x : ∀ u ∈ B₁, u + x ∈ B₂ := fun u hu ↦ by
      have hadd := B.add_narrow_toFinset_subset (by linarith : 0 ≤ 1 + τ) hτ0
        (Finset.add_mem_add hu hx)
      have hrad : 1 + τ + τ = 1 + 2 * τ := by ring
      rwa [hrad] at hadd
    have hshift_negx : ∀ u : G, u + x ∈ B₁ → u ∈ B₂ := fun u hux ↦ by
      have hnegx : -x ∈ (B.narrow τ).toFinset := by
        rw [← (B.narrow τ).neg_toFinset, Finset.mem_neg]
        exact ⟨x, hx, rfl⟩
      have hadd := B.add_narrow_toFinset_subset (by linarith : 0 ≤ 1 + τ) hτ0
        (Finset.add_mem_add hux hnegx)
      have heq : u + x + -x = u := by abel
      have hrad : 1 + τ + τ = 1 + 2 * τ := by ring
      rwa [heq, hrad] at hadd
    have hterm : ∀ u : G, |indFn B₁ (u + x) - indFn B₁ u| ≤
        indFn (B₂ \ B₁) (u + x) + indFn (B₂ \ B₁) u := fun u ↦ by
      by_cases hu : u ∈ B₁
      · by_cases hux : u + x ∈ B₁
        · simp only [indFn_of_mem hu, indFn_of_mem hux, sub_self, abs_zero]
          exact add_nonneg (indFn_nonneg _ _) (indFn_nonneg _ _)
        · have hux2 : u + x ∈ B₂ \ B₁ := Finset.mem_sdiff.mpr ⟨hshift_x u hu, hux⟩
          simp [indFn_of_mem hu, indFn_of_notMem hux, indFn_of_mem hux2, indFn_nonneg]
      · by_cases hux : u + x ∈ B₁
        · have hu2 : u ∈ B₂ \ B₁ := Finset.mem_sdiff.mpr ⟨hshift_negx u hux, hu⟩
          simp [indFn_of_notMem hu, indFn_of_mem hux, indFn_of_mem hu2, indFn_nonneg]
        · simp only [indFn_of_notMem hu, indFn_of_notMem hux, sub_self, abs_zero]
          exact add_nonneg (indFn_nonneg _ _) (indFn_nonneg _ _)
    have hsum_sdiff : ∑ u : G, (indFn (B₂ \ B₁) (u + x) + indFn (B₂ \ B₁) u) ≤
        (1 / 32) * lam ^ 2 * (#B.toFinset : ℝ) := by
      have hsh : ∑ u : G, indFn (B₂ \ B₁) (u + x) = ∑ u : G, indFn (B₂ \ B₁) u :=
        Fintype.sum_equiv (Equiv.addRight x) (fun u ↦ indFn (B₂ \ B₁) (u + x))
          (fun u ↦ indFn (B₂ \ B₁) u) fun _ ↦ rfl
      rw [Finset.sum_add_distrib, hsh, sum_indFn (B₂ \ B₁)]
      have hsdiff_card : (#(B₂ \ B₁) : ℝ) ≤ 24 * (B.rk : ℝ) * τ * (#B.toFinset : ℝ) := by
        rw [Finset.card_sdiff_of_subset hB1_sub_B2, Nat.cast_sub (Finset.card_le_card hB1_sub_B2)]
        have hB2_le := hB.card_narrow_one_add_le (by positivity : 0 ≤ 2 * τ) h12d2τ1
        have hB_le_B1 : (#B.toFinset : ℝ) ≤ (#B₁ : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hB_sub_B1)
        nlinarith
      have h24 : 24 * (B.rk : ℝ) * τ ≤ (1 / 64) * lam ^ 2 := by nlinarith
      calc (#(B₂ \ B₁) : ℝ) + (#(B₂ \ B₁) : ℝ) = 2 * (#(B₂ \ B₁) : ℝ) := by ring
        _ ≤ 2 * (24 * (B.rk : ℝ) * τ * (#B.toFinset : ℝ)) := by gcongr
        _ ≤ 2 * ((1 / 64) * lam ^ 2 * (#B.toFinset : ℝ)) := by gcongr
        _ = (1 / 32) * lam ^ 2 * (#B.toFinset : ℝ) := by ring
    calc |addConv F (indFn B₁) x - addConv F (indFn B₁) 0|
        = |∑ y : G, F y * (indFn B₁ (x - y) - indFn B₁ (-y))| := by
          simp only [addConv_def, zero_sub, ← Finset.sum_sub_distrib, ← mul_sub]
      _ ≤ ∑ y : G, |F y * (indFn B₁ (x - y) - indFn B₁ (-y))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : G, 1 * |indFn B₁ (x - y) - indFn B₁ (-y)| := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hF_nonneg y)]
          exact mul_le_mul_of_nonneg_right
            ((hF_le_ind y).trans (indFn_le_one B₁ y)) (abs_nonneg _)
      _ = ∑ u : G, |indFn B₁ (u + x) - indFn B₁ u| := by
          refine Fintype.sum_equiv (Equiv.neg G) _ _ fun y ↦ ?_
          simp only [Equiv.neg_apply, one_mul]; congr 2; abel_nf
      _ ≤ ∑ u : G, (indFn (B₂ \ B₁) (u + x) + indFn (B₂ \ B₁) u) :=
          Finset.sum_le_sum fun u _ ↦ hterm u
      _ ≤ (1 / 32) * lam ^ 2 * (#B.toFinset : ℝ) := hsum_sdiff
  have hB1_conv_le : addConv (indFn B₁) (indFn B₁) x ≤
      (1 + (1 / 128) * lam ^ 2) * (#B.toFinset : ℝ) := by
    have hcoeff : 1 + 12 * (B.rk : ℝ) * τ ≤ 1 + (1 / 128) * lam ^ 2 := by nlinarith
    calc addConv (indFn B₁) (indFn B₁) x
        ≤ ∑ y : G, indFn B₁ y * 1 := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (indFn_le_one B₁ (x - y)) (indFn_nonneg B₁ y)
      _ = (#B₁ : ℝ) := by simp [sum_indFn]
      _ ≤ (1 + 12 * (B.rk : ℝ) * τ) * (#B.toFinset : ℝ) := hB.card_narrow_one_add_le hτ0 h12dτ1
      _ ≤ (1 + (1 / 128) * lam ^ 2) * (#B.toFinset : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
  have hFF_ge : 2 * ((#A : ℝ) / ((1 + lam) * α)) -
      (1 + (1 / 8) * lam ^ 2) * (#B.toFinset : ℝ) ≤ addConv F F x := by
    have habs_l := (abs_le.mp hdiff_FB1).1
    have hlam2_nn : 0 ≤ lam ^ 2 * (#B.toFinset : ℝ) := by positivity
    linarith [hptwise, hB1_conv_le, hF_B1_zero, habs_l, hlam2_nn]
  have hconv_id : addConv (normMeasFn A)
      (addConv (indFn A) (addConv (normMeasFn T) (normMeasFn T))) x =
      (#A : ℝ)⁻¹ * ((1 + lam) * α) ^ 2 * addConv F F x := by
    have hμ : normMeasFn A = fun y ↦ (#A : ℝ)⁻¹ * indFn A y := by
      ext y; simp [normMeasFn_def, div_eq_inv_mul]
    have hu : addConv (indFn A) (normMeasFn T) = fun y ↦ ((1 + lam) * α) * F y := by
      ext y; dsimp [F]; field_simp
    have hassoc : addConv (indFn A)
        (addConv (indFn A) (addConv (normMeasFn T) (normMeasFn T))) =
        addConv (addConv (indFn A) (normMeasFn T)) (addConv (indFn A) (normMeasFn T)) := by
      conv_lhs => rhs; rw [← addConv_assoc (indFn A) (normMeasFn T) (normMeasFn T)]
      conv_lhs => rhs; rw [addConv_comm (addConv (indFn A) (normMeasFn T)) (normMeasFn T)]
      rw [← addConv_assoc (indFn A) (normMeasFn T) (addConv (indFn A) (normMeasFn T))]
    rw [hμ, addConv_smul_left, hassoc, hu, addConv_smul_left, addConv_smul_right]
    ring
  have hquad_pos : 0 < lam ^ 2 * (7 / 8 - lam / 4 - lam ^ 2 / 8) * α := by
    have h1 : 0 < 7 / 8 - lam / 4 - lam ^ 2 / 8 := by nlinarith
    positivity
  have hfinal : (1 - 2 * lam ^ 2) * α <
      addConv (normMeasFn A) (addConv (indFn A) (addConv (normMeasFn T) (normMeasFn T))) x := by
    rw [hconv_id]
    have hcoeff_nn : 0 ≤ (#A : ℝ)⁻¹ * ((1 + lam) * α) ^ 2 := by positivity
    have h1 : (#A : ℝ)⁻¹ * ((1 + lam) * α) ^ 2 *
        (2 * ((#A : ℝ) / ((1 + lam) * α)) - (1 + (1 / 8) * lam ^ 2) * (#B.toFinset : ℝ)) ≤
        (#A : ℝ)⁻¹ * ((1 + lam) * α) ^ 2 * addConv F F x :=
      mul_le_mul_of_nonneg_left hFF_ge hcoeff_nn
    have hcancel : (#A : ℝ)⁻¹ * ((1 + lam) * α) ^ 2 *
        (2 * ((#A : ℝ) / ((1 + lam) * α)) - (1 + (1 / 8) * lam ^ 2) * (#B.toFinset : ℝ)) =
        2 * (1 + lam) * α -
          (1 + (1 / 8) * lam ^ 2) * (1 + lam) ^ 2 * α * (α * (#B.toFinset : ℝ) / (#A : ℝ)) := by
      field_simp
    have hratio : α * (#B.toFinset : ℝ) / (#A : ℝ) ≤ 1 := (div_le_one hApos).mpr hA
    have hnonneg : 0 ≤ (1 + (1 / 8) * lam ^ 2) * (1 + lam) ^ 2 * α := by positivity
    have hmul : (1 + (1 / 8) * lam ^ 2) * (1 + lam) ^ 2 * α *
        (α * (#B.toFinset : ℝ) / (#A : ℝ)) ≤
        (1 + (1 / 8) * lam ^ 2) * (1 + lam) ^ 2 * α * 1 :=
      mul_le_mul_of_nonneg_left hratio hnonneg
    have h2 : 2 * (1 + lam) * α - (1 + (1 / 8) * lam ^ 2) * (1 + lam) ^ 2 * α * 1 ≤
        2 * (1 + lam) * α -
          (1 + (1 / 8) * lam ^ 2) * (1 + lam) ^ 2 * α * (α * (#B.toFinset : ℝ) / (#A : ℝ)) :=
      sub_le_sub_left hmul _
    have hpoly : 2 * (1 + lam) * α - (1 + (1 / 8) * lam ^ 2) * (1 + lam) ^ 2 * α * 1 =
        (1 - 2 * lam ^ 2) * α + lam ^ 2 * (7 / 8 - lam / 4 - lam ^ 2 / 8) * α := by
      ring
    linarith only [h1, hcancel, h2, hpoly, hquad_pos]
  linarith only [hdev, hfinal]

end Deviation

end Papers.arxiv_1810_12791
