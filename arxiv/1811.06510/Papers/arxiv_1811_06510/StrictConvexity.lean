module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v2 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06510.EntropyCounting

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Strict Convexity Inequality for Imbalanced Two-Point Distributions

This module formalizes Claim 9 and Appendix A from Rao and Yehudayoff,
*"Anti-concentration in most directions"* (`arXiv:1811.06510v2`, `CC BY 4.0`):

* For every `κ > 0`, there exists `c₁ ∈ (0, 1 / 2]` such that for any two-point distribution `W`
  on `{±1}` with `min (Pr[W = 1]) (Pr[W = -1]) ≥ κ`, any `α₁ ≥ 2 * α_{-1} ≥ 0`, and any
  `ν ∈ (0, 1]`, `(E[α_W]) ^ (1 + ν) ≤ (1 - c₁ * ν) * E[α_W ^ (1 + ν)]`.

The proof avoids the omitted `-ν` term in Appendix A by using convexity/concavity of `phiFun` in
`p`, monotonicity in `ξ = α_{-1} / α₁`, and a uniform `ν`-derivative lower bound at both
endpoints `p = κ` and `p = 1 - κ` via `Real.strictConvexOn_mul_log`.

## Main declarations

* `Papers.arxiv_1811_06510.clm_minPhi_prob`:
  two-weight form of Claim 9.
* `Papers.arxiv_1811_06510.clm_minPhi`:
  `PMF ℤ` form of Claim 9.

## Source correspondence

* `main.tex` (`arXiv:1811.06510v2`):
  * Claim 9 (lines 1157–1166) and Appendix A (lines 2193–2262):
    `clm_minPhi`, `clm_minPhi_prob`.

## Formalization notes

* Appendix A (`main.tex` lines 2215–2224): the proof of Claim 9 omits `-ν` when bounding
  `∂Φ/∂p` and asserts `∂Φ/∂p > 0` and that `Φ` is minimized at `p = κ`. The claim statement
  itself holds and is proved here directly. See `README.md` (`## Formalization Notes`) and
  `Papers/arxiv_1811_06510/Errata.lean`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_1811_06510

section StrictConvexityClaim

private noncomputable def phiFun (ξ p ν : ℝ) : ℝ :=
  (p + (1 - p) * ξ ^ (1 + ν)) - (p + (1 - p) * ξ) ^ (1 + ν)

private lemma endpoint_log_gap_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < 2 * p * Real.log 2 - (1 + p) * Real.log (1 + p) := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hsum : (1 - p) + p = 1 := by ring
  have hconv := Real.strictConvexOn_mul_log.2 (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ≠ 2) h1mp hp0 hsum
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconv
  have hlin : (1 - p) * 1 + p * 2 = 1 + p := by ring
  rw [hlin] at hconv
  linarith

private lemma phiFun_half_endpoint_ge {p ν : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    ((2 * p * Real.log 2 - (1 + p) * Real.log (1 + p)) / 4) * ν ≤ phiFun (1 / 2) p ν := by
  let ψ : ℝ → ℝ := fun ζ ↦ phiFun (1 / 2) p ζ
  let d : ℝ := (2 * p * Real.log 2 - (1 + p) * Real.log (1 + p)) / 4
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ, phiFun]
    norm_num
  have hcont : ContinuousOn ψ (Set.Icc 0 ν) := by
    dsimp [ψ, phiFun]
    have h1 : Continuous fun ζ : ℝ ↦ p + (1 - p) * (1 / 2 : ℝ) ^ (1 + ζ) :=
      continuous_const.add (continuous_const.mul
        ((continuous_const.rpow (continuous_const.add continuous_id)
          (fun _ ↦ Or.inl (by norm_num)))))
    have h2 : Continuous fun ζ : ℝ ↦ ((p + (1 - p) * (1 / 2 : ℝ)) : ℝ) ^ (1 + ζ) :=
      continuous_const.rpow (continuous_const.add continuous_id)
        (fun _ ↦ Or.inl (by linarith))
    exact (h1.sub h2).continuousOn
  let hp_half_pos : 0 < (1 + p) / 2 := by linarith
  let ψ' : ℝ → ℝ := fun ζ ↦
    (1 - p) * Real.log (1 / 2) * (1 / 2 : ℝ) ^ (1 + ζ) -
      Real.log ((1 + p) / 2) * ((1 + p) / 2) ^ (1 + ζ)
  have hderiv : ∀ ζ ∈ Set.Ioo 0 ν, HasDerivAt ψ (ψ' ζ) ζ := by
    intro ζ _
    have hid : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 ζ := (hasDerivAt_id ζ).const_add 1
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) ^ (1 + t))
        ((1 / 2 : ℝ) ^ (1 + ζ) * Real.log (1 / 2) * 1) ζ :=
      (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 1 / 2) (1 + ζ)).hasDerivAt.comp
        ζ hid
    have hd2 : HasDerivAt (fun t : ℝ ↦ ((1 + p) / 2) ^ (1 + t))
        (((1 + p) / 2) ^ (1 + ζ) * Real.log ((1 + p) / 2) * 1) ζ :=
      (Real.hasStrictDerivAt_const_rpow hp_half_pos (1 + ζ)).hasDerivAt.comp ζ hid
    have hsub := ((hd1.const_mul (1 - p)).const_add p).sub hd2
    have hfun_eq : ((fun x : ℝ ↦ p + (1 - p) * (1 / 2 : ℝ) ^ (1 + x)) -
        fun t : ℝ ↦ ((1 + p) / 2) ^ (1 + t)) = ψ := by
      ext t
      dsimp [ψ, phiFun]
      have harg : p + (1 - p) * (1 / 2 : ℝ) = (1 + p) / 2 := by ring
      rw [harg]
    rw [hfun_eq] at hsub
    exact hsub.congr_deriv (by dsimp [ψ']; ring)
  obtain ⟨ζ, hζmem, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hν0 hcont hderiv
  have hζ0 : 0 < ζ := hζmem.1
  have hζ1 : ζ ≤ 1 := hζmem.2.le.trans hν1
  have hψ'_ge : d ≤ ψ' ζ := by
    have hlog_neg : Real.log ((1 + p) / 2) < 0 :=
      Real.log_neg hp_half_pos (by linarith)
    have hpow_1p : (1 + p) ≤ (1 + p) ^ (1 + ζ) := by
      calc
        1 + p = (1 + p) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 + p) ^ (1 + ζ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hpow_split : ((1 + p) / 2) ^ (1 + ζ) = (1 + p) ^ (1 + ζ) * (1 / 2 : ℝ) ^ (1 + ζ) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by norm_num)]
      norm_num
    have hfac : ψ' ζ = (1 / 2 : ℝ) ^ (1 + ζ) *
        ((1 - p) * Real.log (1 / 2) - Real.log ((1 + p) / 2) * (1 + p) ^ (1 + ζ)) := by
      dsimp [ψ']
      rw [hpow_split]
      ring
    have hinner_ge : 2 * p * Real.log 2 - (1 + p) * Real.log (1 + p) ≤
        (1 - p) * Real.log (1 / 2) - Real.log ((1 + p) / 2) * (1 + p) ^ (1 + ζ) := by
      have hid0 : 2 * p * Real.log 2 - (1 + p) * Real.log (1 + p) =
          (1 - p) * Real.log (1 / 2) - Real.log ((1 + p) / 2) * (1 + p) := by
        rw [one_div, Real.log_inv, Real.log_div (by linarith) (by norm_num)]
        ring
      rw [hid0]
      nlinarith
    have hgap_pos : 0 < 2 * p * Real.log 2 - (1 + p) * Real.log (1 + p) :=
      endpoint_log_gap_pos hp0 hp1
    have hhalf_ge : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 + ζ) := by
      have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 + ζ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      norm_num at h2
      exact h2
    rw [hfac]
    calc
      d = (1 / 4 : ℝ) * (2 * p * Real.log 2 - (1 + p) * Real.log (1 + p)) := by
          dsimp [d]; ring
      _ ≤ (1 / 2 : ℝ) ^ (1 + ζ) * (2 * p * Real.log 2 - (1 + p) * Real.log (1 + p)) :=
          mul_le_mul_of_nonneg_right hhalf_ge hgap_pos.le
      _ ≤ (1 / 2 : ℝ) ^ (1 + ζ) *
            ((1 - p) * Real.log (1 / 2) - Real.log ((1 + p) / 2) * (1 + p) ^ (1 + ζ)) :=
          mul_le_mul_of_nonneg_left hinner_ge (Real.rpow_pos_of_pos (by norm_num) _).le
  have hslope_eq : ψ ν = ψ' ζ * ν := by
    rw [hψ0, sub_zero, sub_zero] at hslope
    rw [hslope, div_mul_cancel₀ _ hν0.ne']
  change d * ν ≤ ψ ν
  rw [hslope_eq]
  exact mul_le_mul_of_nonneg_right hψ'_ge hν0.le

private lemma phiFun_half_ge_of_mem_Icc {κ p ν : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2)
    (hp_lo : κ ≤ p) (hp_hi : p ≤ 1 - κ) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    min ((2 * κ * Real.log 2 - (1 + κ) * Real.log (1 + κ)) / 4)
        ((2 * (1 - κ) * Real.log 2 - (1 + (1 - κ)) * Real.log (1 + (1 - κ))) / 4) * ν ≤
      phiFun (1 / 2) p ν := by
  let c₁ := min ((2 * κ * Real.log 2 - (1 + κ) * Real.log (1 + κ)) / 4)
    ((2 * (1 - κ) * Real.log 2 - (1 + (1 - κ)) * Real.log (1 + (1 - κ))) / 4)
  rcases eq_or_lt_of_le hκ1 with rfl | hκlt
  · have hp_eq : p = 1 / 2 := by linarith
    subst hp_eq
    have h := phiFun_half_endpoint_ge (p := 1 / 2) (by norm_num) (by norm_num) hν0 hν1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, min_self]
    exact h
  · have hdenom : 0 < 1 - 2 * κ := by linarith
    let t : ℝ := (p - κ) / (1 - 2 * κ)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hdenom.le
    have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (by linarith)
    have hp_comb : p = (1 - t) * κ + t * (1 - κ) := by
      dsimp [t]
      rw [show (1 - (p - κ) / (1 - 2 * κ)) * κ + (p - κ) / (1 - 2 * κ) * (1 - κ) =
          κ + ((p - κ) / (1 - 2 * κ)) * (1 - 2 * κ) by ring, div_mul_cancel₀ _ hdenom.ne']
      ring
    let a : ℝ := κ + (1 - κ) * (1 / 2)
    let b : ℝ := (1 - κ) + (1 - (1 - κ)) * (1 / 2)
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hcomb_ab : p + (1 - p) * (1 / 2) = (1 - t) * a + t * b := by
      rw [hp_comb]; dsimp [a, b]; ring
    have hconv := (convexOn_rpow (by linarith : (1 : ℝ) ≤ 1 + ν)).2
      (Set.mem_Ici.mpr ha0) (Set.mem_Ici.mpr hb0) (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hconv
    have hcomb_lin : p + (1 - p) * (1 / 2 : ℝ) ^ (1 + ν) =
        (1 - t) * (κ + (1 - κ) * (1 / 2 : ℝ) ^ (1 + ν)) +
          t * ((1 - κ) + (1 - (1 - κ)) * (1 / 2 : ℝ) ^ (1 + ν)) := by
      rw [hp_comb]; ring
    have hphi_comb : (1 - t) * phiFun (1 / 2) κ ν + t * phiFun (1 / 2) (1 - κ) ν ≤
        phiFun (1 / 2) p ν := by
      dsimp [phiFun]
      rw [hcomb_lin, hcomb_ab]
      linarith
    have h1 := phiFun_half_endpoint_ge hκ0 (by linarith) hν0 hν1
    have h2 := phiFun_half_endpoint_ge (by linarith : 0 < 1 - κ) (by linarith) hν0 hν1
    have hc1_le1 : c₁ ≤ (2 * κ * Real.log 2 - (1 + κ) * Real.log (1 + κ)) / 4 := min_le_left _ _
    have hc1_le2 : c₁ ≤ (2 * (1 - κ) * Real.log 2 -
        (1 + (1 - κ)) * Real.log (1 + (1 - κ))) / 4 := min_le_right _ _
    have h1' : c₁ * ν ≤ phiFun (1 / 2) κ ν :=
      (mul_le_mul_of_nonneg_right hc1_le1 hν0.le).trans h1
    have h2' : c₁ * ν ≤ phiFun (1 / 2) (1 - κ) ν :=
      (mul_le_mul_of_nonneg_right hc1_le2 hν0.le).trans h2
    calc
      c₁ * ν = (1 - t) * (c₁ * ν) + t * (c₁ * ν) := by ring
      _ ≤ (1 - t) * phiFun (1 / 2) κ ν + t * phiFun (1 / 2) (1 - κ) ν :=
          add_le_add (mul_le_mul_of_nonneg_left h1' (sub_nonneg.mpr ht1))
            (mul_le_mul_of_nonneg_left h2' ht0)
      _ ≤ phiFun (1 / 2) p ν := hphi_comb

private lemma phiFun_antitone_xi {p ν ξ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hν0 : 0 < ν)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1 / 2) :
    phiFun (1 / 2) p ν ≤ phiFun ξ p ν := by
  rcases eq_or_lt_of_le hξ1 with rfl | hξlt
  · exact le_rfl
  · let g : ℝ → ℝ := fun t ↦ phiFun t p ν
    have hcont : ContinuousOn g (Set.Icc ξ (1 / 2)) := by
      dsimp [g, phiFun]
      have hc1 : ContinuousOn (fun t : ℝ ↦ p + (1 - p) * t ^ (1 + ν)) (Set.Icc ξ (1 / 2)) :=
        continuousOn_const.add (continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))
      have hc2 : ContinuousOn (fun t : ℝ ↦ (p + (1 - p) * t) ^ (1 + ν)) (Set.Icc ξ (1 / 2)) :=
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).rpow_const
          fun _ _ ↦ Or.inr (by linarith)
      exact hc1.sub hc2
    let g' : ℝ → ℝ := fun t ↦ (1 - p) * (1 + ν) * (t ^ ν - (p + (1 - p) * t) ^ ν)
    have hderiv : ∀ t ∈ Set.Ioo ξ (1 / 2), HasDerivAt g (g' t) t := by
      intro t ht
      have ht0 : 0 < t := hξ0.trans_lt ht.1
      have hpt0 : 0 < p + (1 - p) * t := by nlinarith
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (1 + ν)) ((1 + ν) * t ^ (1 + ν - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
      have hd_lin : HasDerivAt (fun s : ℝ ↦ p + (1 - p) * s) (1 - p) t :=
        (((hasDerivAt_id t).const_mul (1 - p)).const_add p).congr_deriv (mul_one _)
      have hd2 := hd_lin.rpow_const (p := 1 + ν) (Or.inl hpt0.ne')
      have hsub := ((hd1.const_mul (1 - p)).const_add p).sub hd2
      have hfun : ((fun x : ℝ ↦ p + (1 - p) * x ^ (1 + ν)) -
          fun s : ℝ ↦ (p + (1 - p) * s) ^ (1 + ν)) = g := by
        ext s; rfl
      rw [hfun] at hsub
      exact hsub.congr_deriv (by dsimp [g']; rw [show 1 + ν - 1 = ν by ring]; ring)
    obtain ⟨t, htmem, hslope⟩ := exists_hasDerivAt_eq_slope g g' hξlt hcont hderiv
    have ht0 : 0 ≤ t := hξ0.trans htmem.1.le
    have hlt_lin : t ≤ p + (1 - p) * t := by
      have : t < 1 := htmem.2.trans (by norm_num)
      nlinarith
    have hg'_nonpos : g' t ≤ 0 := by
      dsimp [g']
      have hrpow : t ^ ν ≤ (p + (1 - p) * t) ^ ν :=
        Real.rpow_le_rpow ht0 hlt_lin hν0.le
      have hfac : 0 ≤ (1 - p) * (1 + ν) := by nlinarith
      nlinarith
    have hdiff_nonpos : g (1 / 2) - g ξ ≤ 0 := by
      have hpos : 0 < 1 / 2 - ξ := sub_pos.mpr hξlt
      have heq : g (1 / 2) - g ξ = g' t * (1 / 2 - ξ) := by
        rw [hslope, div_mul_cancel₀ _ hpos.ne']
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg hg'_nonpos hpos.le
    exact sub_nonpos.mp hdiff_nonpos

/-- **Two-point strict convexity inequality (Claim 9, two-weight form)**: for every `κ > 0`,
there exists `c₁ ∈ (0, 1 / 2]` such that for any weights `p₁, pm₁ ≥ 0` with `p₁ + pm₁ = 1` and
`κ ≤ min p₁ pm₁`, any `0 ≤ αm₁` with `2 * αm₁ ≤ α₁`, and any `ν ∈ (0, 1]`,
`(p₁ * α₁ + pm₁ * αm₁) ^ (1 + ν) ≤ (1 - c₁ * ν) * (p₁ * α₁ ^ (1 + ν) + pm₁ * αm₁ ^ (1 + ν))`. -/
theorem clm_minPhi_prob {κ : ℝ} (hκ : 0 < κ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 2 ∧
      ∀ {p₁ pm₁ α₁ αm₁ ν : ℝ}, 0 ≤ p₁ → 0 ≤ pm₁ → p₁ + pm₁ = 1 → κ ≤ min p₁ pm₁ →
        0 ≤ αm₁ → 2 * αm₁ ≤ α₁ → 0 < ν → ν ≤ 1 →
          (p₁ * α₁ + pm₁ * αm₁) ^ (1 + ν) ≤
            (1 - c₁ * ν) * (p₁ * α₁ ^ (1 + ν) + pm₁ * αm₁ ^ (1 + ν)) := by
  by_cases hκ_half : κ ≤ 1 / 2
  · let raw := min ((2 * κ * Real.log 2 - (1 + κ) * Real.log (1 + κ)) / 4)
      ((2 * (1 - κ) * Real.log 2 - (1 + (1 - κ)) * Real.log (1 + (1 - κ))) / 4)
    have hraw_pos : 0 < raw := lt_min
      (div_pos (endpoint_log_gap_pos hκ (by linarith)) (by norm_num))
      (div_pos (endpoint_log_gap_pos (by linarith) (by linarith)) (by norm_num))
    let c₁ : ℝ := min (1 / 2) raw
    refine ⟨c₁, lt_min (by norm_num) hraw_pos, min_le_left _ _, ?_⟩
    intro p₁ pm₁ α₁ αm₁ ν hp₁ hpm₁ hsum hmin hαm₁ hα₁ hν0 hν1
    have hp_lo : κ ≤ p₁ := hmin.trans (min_le_left _ _)
    have hp_hi : p₁ ≤ 1 - κ := by linarith [hmin.trans (min_le_right p₁ pm₁)]
    have hp_pos : 0 < p₁ := hκ.trans_le hp_lo
    have hp_lt1 : p₁ < 1 := by linarith [hmin.trans (min_le_right p₁ pm₁)]
    rcases eq_or_lt_of_le (by linarith : 0 ≤ α₁) with rfl | hα₁_pos
    · have h0 : αm₁ = 0 := by linarith
      subst h0
      have hexp : (1 + ν) ≠ 0 := by linarith
      simp [Real.zero_rpow hexp]
    · let ξ : ℝ := αm₁ / α₁
      have hξ0 : 0 ≤ ξ := div_nonneg hαm₁ hα₁_pos.le
      have hξ1 : ξ ≤ 1 / 2 := (div_le_iff₀ hα₁_pos).mpr (by linarith)
      have hphi_ge : c₁ * ν ≤ phiFun ξ p₁ ν := by
        calc
          c₁ * ν ≤ raw * ν := mul_le_mul_of_nonneg_right (min_le_right _ _) hν0.le
          _ ≤ phiFun (1 / 2) p₁ ν :=
              phiFun_half_ge_of_mem_Icc hκ hκ_half hp_lo hp_hi hν0 hν1
          _ ≤ phiFun ξ p₁ ν := phiFun_antitone_xi hp_pos hp_lt1 hν0 hξ0 hξ1
      have hnorm_le1 : p₁ + (1 - p₁) * ξ ^ (1 + ν) ≤ 1 := by
        have hξ_le1 : ξ ^ (1 + ν) ≤ 1 := Real.rpow_le_one hξ0 (by linarith) (by linarith)
        nlinarith
      have hnorm_bound : (p₁ + (1 - p₁) * ξ) ^ (1 + ν) ≤
          (1 - c₁ * ν) * (p₁ + (1 - p₁) * ξ ^ (1 + ν)) := by
        have h01 : 0 ≤ c₁ * ν := mul_nonneg (lt_min (by norm_num) hraw_pos).le hν0.le
        have h1 : (p₁ + (1 - p₁) * ξ) ^ (1 + ν) =
            (p₁ + (1 - p₁) * ξ ^ (1 + ν)) - phiFun ξ p₁ ν := by
          dsimp [phiFun]; ring
        rw [h1]
        nlinarith
      have hscale1 : p₁ * α₁ + pm₁ * αm₁ = α₁ * (p₁ + (1 - p₁) * ξ) := by
        have hpm : pm₁ = 1 - p₁ := by linarith
        rw [hpm]
        dsimp [ξ]
        field_simp
      have hscale2 : p₁ * α₁ ^ (1 + ν) + pm₁ * αm₁ ^ (1 + ν) =
          α₁ ^ (1 + ν) * (p₁ + (1 - p₁) * ξ ^ (1 + ν)) := by
        have hpm : pm₁ = 1 - p₁ := by linarith
        rw [hpm]
        have hξp : αm₁ ^ (1 + ν) = α₁ ^ (1 + ν) * ξ ^ (1 + ν) := by
          have : αm₁ = α₁ * ξ := by dsimp [ξ]; field_simp
          rw [this, Real.mul_rpow hα₁_pos.le hξ0]
        rw [hξp]
        ring
      rw [hscale1, hscale2, Real.mul_rpow hα₁_pos.le (by nlinarith)]
      calc
        α₁ ^ (1 + ν) * (p₁ + (1 - p₁) * ξ) ^ (1 + ν)
          ≤ α₁ ^ (1 + ν) * ((1 - c₁ * ν) * (p₁ + (1 - p₁) * ξ ^ (1 + ν))) :=
              mul_le_mul_of_nonneg_left hnorm_bound (Real.rpow_nonneg hα₁_pos.le _)
        _ = (1 - c₁ * ν) * (α₁ ^ (1 + ν) * (p₁ + (1 - p₁) * ξ ^ (1 + ν))) := by ring
  · refine ⟨1 / 2, by norm_num, le_rfl, ?_⟩
    intro p₁ pm₁ _ _ _ _ _ hsum hmin _ _ _ _
    have h1 : min p₁ pm₁ ≤ 1 / 2 := by linarith [min_le_left p₁ pm₁, min_le_right p₁ pm₁]
    exact absurd (hκ.trans_le hmin) (not_lt.mpr (by linarith))

/-- **Claim 9 (PMF version)**: for every `κ > 0`, there is `c₁ > 0` such that for any
`PMF ℤ` supported in `{1, -1}` with `min (Pr[W = 1]) (Pr[W = -1]) ≥ κ`, any `α₁ ≥ 2 α_{-1} ≥ 0`,
and any `0 < ν ≤ 1`, `(E[α_W]) ^ (1 + ν) ≤ (1 - c₁ * ν) * E[α_W ^ (1 + ν)]`. -/
theorem clm_minPhi {κ : ℝ} (hκ : 0 < κ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 2 ∧
      ∀ (W : PMF ℤ), W.support ⊆ ({1, -1} : Set ℤ) →
        κ ≤ min (W 1).toReal (W (-1)).toReal →
        ∀ {α : ℤ → ℝ}, 0 ≤ α (-1) → 2 * α (-1) ≤ α 1 → ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 →
          (∑ w ∈ ({1, -1} : Finset ℤ), (W w).toReal * α w) ^ (1 + ν) ≤
            (1 - c₁ * ν) * ∑ w ∈ ({1, -1} : Finset ℤ), (W w).toReal * α w ^ (1 + ν) := by
  obtain ⟨c₁, hc₁0, hc₁1, hprob⟩ := clm_minPhi_prob hκ
  refine ⟨c₁, hc₁0, hc₁1, fun W hWsub hmin α hαm1 hα1 ν hν0 hν1 ↦ ?_⟩
  have hzero : ∀ w : ℤ, w ∉ ({1, -1} : Finset ℤ) → W w = 0 := by
    intro w hw
    by_contra hne
    have hmem : w ∈ W.support := (PMF.mem_support_iff W w).mpr hne
    exact hw (by simpa using hWsub hmem)
  have hhas : HasSum W (∑ w ∈ ({1, -1} : Finset ℤ), W w) :=
    hasSum_sum_of_ne_finset_zero hzero
  have henn : ∑ w ∈ ({1, -1} : Finset ℤ), W w = 1 := hhas.tsum_eq.symm.trans W.tsum_coe
  have hto := congrArg ENNReal.toReal henn
  rw [ENNReal.toReal_sum (fun w _ ↦ W.apply_ne_top w), ENNReal.toReal_one] at hto
  have hpair1 : ∑ w ∈ ({1, -1} : Finset ℤ), (W w).toReal = (W 1).toReal + (W (-1)).toReal := by
    rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
  have hpair2 : ∑ w ∈ ({1, -1} : Finset ℤ), (W w).toReal * α w =
      (W 1).toReal * α 1 + (W (-1)).toReal * α (-1) := by
    rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
  have hpair3 : ∑ w ∈ ({1, -1} : Finset ℤ), (W w).toReal * α w ^ (1 + ν) =
      (W 1).toReal * α 1 ^ (1 + ν) + (W (-1)).toReal * α (-1) ^ (1 + ν) := by
    rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
  rw [hpair2, hpair3]
  exact hprob ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hpair1 ▸ hto) hmin hαm1 hα1 hν0 hν1

end StrictConvexityClaim

end Papers.arxiv_1811_06510
