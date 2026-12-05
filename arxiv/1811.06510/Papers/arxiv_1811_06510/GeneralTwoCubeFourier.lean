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

public import Papers.arxiv_1811_06510.TwoCubeRates

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Papers.arxiv_1811_06510.TwoCubeAverage
import Papers.arxiv_1811_06510.TwoCubeFourier
import Papers.arxiv_1811_06510.TwoCubeLayerCake

/-!
# General Two-Cube Fourier Decay Theorem (Theorem 8)

This module formalizes Theorem 8 (Section 4, lines 1099–1125 and proof lines
1779–1880) from Rao and Yehudayoff, *"Anti-concentration in most directions"*
(`arXiv:1811.06510v2`, `CC BY 4.0`):

* For every `β : ℝ` and `δ > 0`, there exists `C > 0` such that for any non-degenerate integer
  two-cube `A = twoCube u v ⊆ ℤ^n` (`∀ j, u j ≠ v j`) and any `B ⊆ pmOneFinset n` with
  `|B| ≥ 2^{β n}`, all but at most `2^{n(1 - β + δ)}` directions `x ∈ A` satisfy
  `E_θ[‖E_{Y ∈ B}[exp(2π i θ ⟨x, Y⟩)]‖] ≤ μ_C(A)`.

The proof combines Jensen's inequality with `lemma_techU` (`TwoCubeFourier`), `lemma_techU2`
(`TwoCubeAverage`), the Section 4.3 layer-cake torus bound `integral_exp_neg_mul_circleSinSum_le`
(`TwoCubeLayerCake`), and the forward and reverse coordinate-encoding bounds `card_badJ_le` and
`card_badRevJ_le`.

## Main declarations

* `Papers.arxiv_1811_06510.thm_mainTechU`:
  general two-cube Fourier decay theorem (Theorem 8, generalizing `β > 0` to `β : ℝ`).

## Source correspondence

* `main.tex` (`arXiv:1811.06510v2`):
  * Theorem 8 (lines 1099–1125, proof lines 1779–1880): `thm_mainTechU`.
-/

@[expose] public section

open Filter MeasureTheory PaperLib
open scoped BigOperators

namespace Papers.arxiv_1811_06510

section GeneralTwoCubeFourierTheorem

private lemma rpow_integral_haar_le {f : UnitAddCircle → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ θ, 0 ≤ f θ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ θ : UnitAddCircle, f θ ∂AddCircle.haarAddCircle) ^ p ≤
      ∫ θ : UnitAddCircle, (f θ) ^ p ∂AddCircle.haarAddCircle := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := convexOn_rpow hp
  have hcont_rpow : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ici (0 : ℝ)) := by
    intro x _
    exact (Real.continuousAt_rpow_const x p (Or.inr (by linarith))).continuousWithinAt
  have hf_int : Integrable f AddCircle.haarAddCircle :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfp_cont : Continuous fun θ : UnitAddCircle ↦ (f θ) ^ p := by
    refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
    exact (Real.continuousAt_rpow_const (f θ) p (Or.inr (by linarith))).comp
      hf_cont.continuousAt
  have hfp_int : Integrable (fun θ : UnitAddCircle ↦ (f θ) ^ p) AddCircle.haarAddCircle :=
    hfp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact hconv.map_integral_le hcont_rpow isClosed_Ici (Eventually.of_forall hf_nn) hf_int hfp_int

private lemma rpow_integral_haar_le_of_measurable {f : UnitAddCircle → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ θ, 0 ≤ f θ) (hf_le1 : ∀ θ, f θ ≤ 1) {p : ℝ}
    (hp : 1 ≤ p) :
    (∫ θ : UnitAddCircle, f θ ∂AddCircle.haarAddCircle) ^ p ≤
      ∫ θ : UnitAddCircle, (f θ) ^ p ∂AddCircle.haarAddCircle := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := convexOn_rpow hp
  have hcont_rpow : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ici (0 : ℝ)) := by
    intro x _
    exact (Real.continuousAt_rpow_const x p (Or.inr (by linarith))).continuousWithinAt
  have hf_int : Integrable f AddCircle.haarAddCircle :=
    (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (hf_nn θ)]
        exact hf_le1 θ)
  have hfp_meas : Measurable fun θ : UnitAddCircle ↦ (f θ) ^ p := hf_meas.pow_const p
  have hfp_int : Integrable (fun θ : UnitAddCircle ↦ (f θ) ^ p) AddCircle.haarAddCircle :=
    (integrable_const (1 : ℝ)).mono' hfp_meas.aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn θ) _)]
        exact Real.rpow_le_one (hf_nn θ) (hf_le1 θ) (by linarith))
  exact hconv.map_integral_le hcont_rpow isClosed_Ici (Eventually.of_forall hf_nn) hf_int hfp_int

private lemma intervalIntegral_norm_eq_haarAddCircle {n : ℕ} (B : Finset (Fin n → ℤ))
    (x : Fin n → ℤ) :
    ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
        ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖ =
      ∫ θ : UnitAddCircle, ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖
        ∂AddCircle.haarAddCircle := by
  have hint := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0
    (fun θ : UnitAddCircle ↦
      ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖)
  rw [zero_add] at hint
  have hcoe : ∫ θ in (0 : ℝ)..1,
      ‖(∑ y ∈ B, _root_.fourier (T := (1 : ℝ)) (dotProduct x y) (θ : UnitAddCircle)) /
        (B.card : ℂ)‖ =
      ∫ θ in (0 : ℝ)..1,
        ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ * ((dotProduct x y : ℤ) : ℂ))) /
          (B.card : ℂ)‖ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [_root_.fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
    congr 1
    ring
  have hhaar := (AddCircle.integral_haarAddCircle (T := (1 : ℝ))
    (f := fun θ : UnitAddCircle ↦
      ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖)).symm
  rw [inv_one, one_smul] at hhaar
  rw [← hcoe, hint, hhaar]

private noncomputable def badPairExp {n : ℕ} (u v : Fin n → ℤ)
    (Bad B : Finset (Fin n → ℤ)) (hBad : Bad.Nonempty) (hB : B.Nonempty)
    (c ν κ : ℝ) (x y : Fin n → ℤ) : ℝ :=
  ∫ θ : UnitAddCircle, Real.exp (-c * ν *
    circleSinSum u v (twoCubeGoodG u v (uniformFinsetPMF Bad hBad) (uniformFinsetPMF B hB) κ x y)
      θ) ∂AddCircle.haarAddCircle

private lemma badPairExp_def {n : ℕ} (u v : Fin n → ℤ)
    (Bad B : Finset (Fin n → ℤ)) (hBad : Bad.Nonempty) (hB : B.Nonempty)
    (c ν κ : ℝ) (x y : Fin n → ℤ) :
    badPairExp u v Bad B hBad hB c ν κ x y =
      ∫ θ : UnitAddCircle, Real.exp (-c * ν *
        circleSinSum u v
          (twoCubeGoodG u v (uniformFinsetPMF Bad hBad) (uniformFinsetPMF B hB) κ x y)
          θ) ∂AddCircle.haarAddCircle :=
  rfl

private lemma badPairExp_le_one {n : ℕ} (u v : Fin n → ℤ) (Bad B : Finset (Fin n → ℤ))
    (hBad : Bad.Nonempty) (hB : B.Nonempty) {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (κ : ℝ) (x y : Fin n → ℤ) :
    badPairExp u v Bad B hBad hB c ν κ x y ≤ 1 := by
  rw [badPairExp_def]
  have hpt : ∀ θ : UnitAddCircle,
      Real.exp (-c * ν * circleSinSum u v
        (twoCubeGoodG u v (uniformFinsetPMF Bad hBad) (uniformFinsetPMF B hB) κ x y) θ) ≤
        (1 : ℝ) := fun θ ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith)
      (circleSinSum_nonneg _ _ _ θ))
  have hc_cont : Continuous fun θ : UnitAddCircle ↦
      Real.exp (-c * ν * circleSinSum u v
        (twoCubeGoodG u v (uniformFinsetPMF Bad hBad) (uniformFinsetPMF B hB) κ x y) θ) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_circleSinSum u v _))
  have hm := integral_mono (hc_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    (integrable_const (μ := AddCircle.haarAddCircle) (1 : ℝ)) hpt
  have h1 : ∫ _θ : UnitAddCircle, (1 : ℝ) ∂AddCircle.haarAddCircle = 1 := by simp
  exact hm.trans_eq h1

private lemma twoCubeGoodG_card_ge {n : ℕ} {u v : Fin n → ℤ}
    {Bad B : Finset (Fin n → ℤ)} (hBad : Bad.Nonempty) (hB : B.Nonempty)
    {α β δ lam κ : ℝ} (hn_pos : 0 < n) (h7lam : 7 * lam ≤ δ) (hαβ : 1 + δ < α + β)
    {x y : Fin n → ℤ}
    (hx : (n : ℝ) * (α - 3 * lam) <
      ((revGoodJ u v (uniformFinsetPMF Bad hBad) κ x).card : ℝ))
    (hy : (n : ℝ) * (β - 3 * lam) < ((goodJ (uniformFinsetPMF B hB) κ y).card : ℝ)) :
    lam * (n : ℝ) ≤
      ((twoCubeGoodG u v (uniformFinsetPMF Bad hBad) (uniformFinsetPMF B hB) κ x y).card : ℝ) := by
  let X := uniformFinsetPMF Bad hBad
  let Y := uniformFinsetPMF B hB
  have hinc := Finset.card_inter_add_card_union (revGoodJ u v X κ x) (goodJ Y κ y)
  have hunion : (revGoodJ u v X κ x ∪ goodJ Y κ y).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (revGoodJ u v X κ x ∪ goodJ Y κ y)
  have hnat : (revGoodJ u v X κ x).card + (goodJ Y κ y).card ≤
      (twoCubeGoodG u v X Y κ x y).card + n := by
    rw [twoCubeGoodG_def]
    omega
  have hreal : ((revGoodJ u v X κ x).card : ℝ) + ((goodJ Y κ y).card : ℝ) ≤
      ((twoCubeGoodG u v X Y κ x y).card : ℝ) + (n : ℝ) := by
    exact_mod_cast hnat
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hmul : (n : ℝ) * (1 + δ) < (n : ℝ) * (α + β) := mul_lt_mul_of_pos_left hαβ hn_posR
  have h7 : (n : ℝ) * (7 * lam) ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_left h7lam hn_posR.le
  linarith

private lemma badPairExp_good_le {n : ℕ} {u v : Fin n → ℤ} (huv : ∀ j : Fin n, u j ≠ v j)
    {Bad B : Finset (Fin n → ℤ)} (hBad : Bad.Nonempty) (hB : B.Nonempty)
    {lam c ν κ : ℝ} (hlam : 0 < lam) (hn : 0 < n) (hc : 0 < c) (hν : 0 < ν)
    {x y : Fin n → ℤ}
    (hG : lam * (n : ℝ) ≤
      ((twoCubeGoodG u v (uniformFinsetPMF Bad hBad) (uniformFinsetPMF B hB) κ x y).card : ℝ))
    (ℓ : ℕ+) :
    badPairExp u v Bad B hBad hB c ν κ x y ≤
      Real.exp (-(c * ν * lam * (n : ℝ) / 4)) +
        4 * (twoCubeCollisionCount u v ℓ : ℝ) /
          (Real.sqrt (c * ν) * ((lam * (n : ℝ)) ^ (2 * (ℓ : ℕ)) *
            Real.sqrt (lam * (n : ℝ)))) := by
  have hd_ne : ∀ j ∈ twoCubeGoodG u v (uniformFinsetPMF Bad hBad)
      (uniformFinsetPMF B hB) κ x y, twoCubeDiff u v j ≠ 0 := fun j _ ↦ by
    rw [twoCubeDiff_apply]
    exact sub_ne_zero.mpr (huv j)
  exact integral_exp_neg_mul_circleSinSum_le hd_ne hlam hn hG hc hν ℓ

private noncomputable def badGTheta {n : ℕ} (u v : Fin n → ℤ) (Bad B : Finset (Fin n → ℤ))
    (hBad_ne : Bad.Nonempty) (θ : UnitAddCircle) : ℝ :=
  ∑ x ∈ twoCubeFinset u v, (uniformFinsetPMF Bad hBad_ne x).toReal *
    ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖

private noncomputable def badFInner {n : ℕ} (u v : Fin n → ℤ) (Bad B : Finset (Fin n → ℤ))
    (hBad_ne : Bad.Nonempty) (hB_ne : B.Nonempty) (c₀ ν κ : ℝ) (θ : UnitAddCircle)
    (y : Fin n → ℤ) : ℝ :=
  ∑ x ∈ twoCubeFinset u v, (uniformFinsetPMF Bad hBad_ne x).toReal *
    ∏ j ∈ goodJ (uniformFinsetPMF B hB_ne) κ y,
      (1 - c₀ * ν * Real.sin (condPhase (uniformFinsetPMF B hB_ne)
        (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)) (fun i ↦ (x i : ℝ)) j y +
        (x j : ℝ) * (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ))) ^ 2)

private lemma badFInner_def {n : ℕ} (u v : Fin n → ℤ) (Bad B : Finset (Fin n → ℤ))
    (hBad_ne : Bad.Nonempty) (hB_ne : B.Nonempty) (c₀ ν κ : ℝ) (θ : UnitAddCircle)
    (y : Fin n → ℤ) :
    badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ y =
      ∑ x ∈ twoCubeFinset u v, (uniformFinsetPMF Bad hBad_ne x).toReal *
        ∏ j ∈ goodJ (uniformFinsetPMF B hB_ne) κ y,
          (1 - c₀ * ν * Real.sin (condPhase (uniformFinsetPMF B hB_ne)
            (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)) (fun i ↦ (x i : ℝ)) j y +
            (x j : ℝ) * (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ))) ^ 2) :=
  rfl

private noncomputable def badH {n : ℕ} (u v : Fin n → ℤ) (Bad B : Finset (Fin n → ℤ))
    (hBad_ne : Bad.Nonempty) (hB_ne : B.Nonempty) (c₀ ν κ : ℝ) (θ : UnitAddCircle) : ℝ :=
  ∑ y ∈ pmOneFinset n, (uniformFinsetPMF B hB_ne y).toReal *
    badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ y

private lemma badH_def {n : ℕ} (u v : Fin n → ℤ) (Bad B : Finset (Fin n → ℤ))
    (hBad_ne : Bad.Nonempty) (hB_ne : B.Nonempty) (c₀ ν κ : ℝ) (θ : UnitAddCircle) :
    badH u v Bad B hBad_ne hB_ne c₀ ν κ θ =
      ∑ y ∈ pmOneFinset n, (uniformFinsetPMF B hB_ne y).toReal *
        badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ y :=
  rfl

private lemma uniformBad_support_subset {n : ℕ} {u v : Fin n → ℤ} {Bad : Finset (Fin n → ℤ)}
    (hBad_sub : Bad ⊆ twoCubeFinset u v) (hBad_ne : Bad.Nonempty) :
    (uniformFinsetPMF Bad hBad_ne).support ⊆ twoCube u v := by
  intro x hx
  have hx_pos : 0 < (uniformFinsetPMF Bad hBad_ne x).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ x).mp hx)
      ((uniformFinsetPMF Bad hBad_ne).apply_ne_top x)
  have hx_mem : x ∈ Bad := by
    by_contra hnot
    have h0 : (uniformFinsetPMF Bad hBad_ne x).toReal = 0 := by
      rw [uniformFinsetPMF_toReal hBad_ne x]
      simp [hnot]
    exact hx_pos.ne' h0
  exact (coe_twoCubeFinset u v) ▸ Finset.mem_coe.mpr (hBad_sub hx_mem)

private lemma twoCube_inner_rpow_le {n : ℕ} {u v : Fin n → ℤ}
    {Bad B : Finset (Fin n → ℤ)} (hBad_sub : Bad ⊆ twoCubeFinset u v) (hBad_ne : Bad.Nonempty)
    (hBsub : B ⊆ pmOneFinset n) (hB_ne : B.Nonempty) {κ c₀ ν : ℝ} (hc₀0 : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (htechU : ∀ (n' : ℕ) (ν' : ℝ), 0 < ν' → ν' ≤ 1 →
      ∀ (η : ℝ) (x : Fin n' → ℝ) (Y : PMF (Fin n' → ℤ)),
        Y.support ⊆ pmOneCube n' →
        ‖∑ y ∈ pmOneFinset n', ((Y y).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner x y)‖ ^ (1 + ν') ≤
          ∑ y ∈ pmOneFinset n', (Y y).toReal *
            ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν' * Real.sin (condPhase Y η x j y + x j * η) ^ 2)) :
    (∀ θ : UnitAddCircle,
      (badGTheta u v Bad B hBad_ne θ) ^ (1 + ν) ≤ badH u v Bad B hBad_ne hB_ne c₀ ν κ θ) ∧
    (∀ (θ : UnitAddCircle) (y : Fin n → ℤ),
      0 ≤ badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ y ∧
        badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ y ≤ 1) := by
  let X := uniformFinsetPMF Bad hBad_ne
  let Y := uniformFinsetPMF B hB_ne
  have hX_sub : X.support ⊆ twoCube u v := uniformBad_support_subset hBad_sub hBad_ne
  have hY_sub : Y.support ⊆ pmOneCube n := uniformFinsetPMF_support_subset hB_ne hBsub
  have hX_sum1 : ∑ x ∈ twoCubeFinset u v, (X x).toReal = 1 := sum_twoCubeFinset_toReal_eq_one hX_sub
  have hcν1 : c₀ * ν ≤ 1 := mul_le_mul hc₀1 hν1 hν0.le zero_le_one |>.trans_eq (one_mul 1)
  have hcv0 : 0 ≤ c₀ * ν := mul_nonneg hc₀0.le hν0.le
  have hfac_Icc : ∀ (θ : UnitAddCircle) (x y : Fin n → ℤ) (j : Fin n),
      0 ≤ 1 - c₀ * ν * Real.sin (condPhase Y (2 * Real.pi *
        (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)) (fun i ↦ (x i : ℝ)) j y +
        (x j : ℝ) * (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ))) ^ 2 ∧
      1 - c₀ * ν * Real.sin (condPhase Y (2 * Real.pi *
        (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)) (fun i ↦ (x i : ℝ)) j y +
        (x j : ℝ) * (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ))) ^ 2 ≤ 1 := by
    intro θ x y j
    have hsin1 := Real.sin_sq_le_one (condPhase Y (2 * Real.pi *
      (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)) (fun i ↦ (x i : ℝ)) j y +
      (x j : ℝ) * (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)))
    have hsin0 := sq_nonneg (Real.sin (condPhase Y (2 * Real.pi *
      (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)) (fun i ↦ (x i : ℝ)) j y +
      (x j : ℝ) * (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ))))
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨fun θ ↦ ?_, fun θ y ↦ ⟨?_, ?_⟩⟩
  · let η : ℝ := 2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)
    have h1 : (badGTheta u v Bad B hBad_ne θ) ^ (1 + ν) ≤
        ∑ x ∈ twoCubeFinset u v, (X x).toReal *
          ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖ ^ (1 + ν) :=
      Real.rpow_arith_mean_le_arith_mean_rpow (twoCubeFinset u v) (fun x ↦ (X x).toReal)
        (fun x ↦ ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖)
        (fun _ _ ↦ ENNReal.toReal_nonneg) hX_sum1 (fun _ _ ↦ norm_nonneg _) (by linarith)
    have h2 : ∑ x ∈ twoCubeFinset u v, (X x).toReal *
          ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖ ^ (1 + ν) ≤
        ∑ x ∈ twoCubeFinset u v, (X x).toReal * ∑ y ∈ pmOneFinset n, (Y y).toReal *
          ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν * Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y +
            (x j : ℝ) * η) ^ 2) := by
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [norm_sum_div_card_fourier_eq hBsub hB_ne x θ]
      exact htechU n ν hν0 hν1 η (fun i ↦ (x i : ℝ)) Y hY_sub
    have hswap_sum :
        ∑ x ∈ twoCubeFinset u v, (X x).toReal * ∑ y ∈ pmOneFinset n, (Y y).toReal *
            ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν * Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y +
              (x j : ℝ) * η) ^ 2) =
          badH u v Bad B hBad_ne hB_ne c₀ ν κ θ := by
      rw [badH_def]
      simp_rw [badFInner_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [Y, X, η]
      ring
    exact (h1.trans h2).trans_eq hswap_sum
  · exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.prod_nonneg fun j _ ↦ (hfac_Icc θ x y j).1)
  · have hprod_le1 : ∀ x : Fin n → ℤ,
        ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν * Real.sin (condPhase Y (2 * Real.pi *
          (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)) (fun i ↦ (x i : ℝ)) j y +
          (x j : ℝ) * (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ))) ^ 2) ≤ 1 :=
      fun x ↦ Finset.prod_le_one₀ (fun j _ ↦ (hfac_Icc θ x y j).1)
        (fun j _ ↦ (hfac_Icc θ x y j).2)
    calc
      badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ y ≤
          ∑ x ∈ twoCubeFinset u v, (X x).toReal * 1 :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hprod_le1 x) ENNReal.toReal_nonneg
      _ = 1 := by simpa [X] using hX_sum1

private lemma twoCube_mu_rpow_le_integral_H {n : ℕ} {u v : Fin n → ℤ}
    {Bad B : Finset (Fin n → ℤ)} (hBad_sub : Bad ⊆ twoCubeFinset u v) (hBad_ne : Bad.Nonempty)
    (hBsub : B ⊆ pmOneFinset n) (hB_ne : B.Nonempty) {κ c₀ μ ν : ℝ} (hμ0 : 0 ≤ μ)
    (hν0 : 0 < ν)
    (hμ_le : ∀ x ∈ Bad, μ ≤
      ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
        ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖)
    (hinner_bd : ∀ θ : UnitAddCircle,
      (badGTheta u v Bad B hBad_ne θ) ^ (1 + ν) ≤ badH u v Bad B hBad_ne hB_ne c₀ ν κ θ)
    (hFinner_bounds : ∀ (θ : UnitAddCircle) (y : Fin n → ℤ),
      0 ≤ badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ y ∧
        badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ y ≤ 1) :
    μ ^ ((1 + ν) ^ 2) ≤
        (∫ θ : UnitAddCircle, badH u v Bad B hBad_ne hB_ne c₀ ν κ θ
          ∂AddCircle.haarAddCircle) ^ (1 + ν) ∧
      Measurable (badH u v Bad B hBad_ne hB_ne c₀ ν κ) ∧
      (∀ θ : UnitAddCircle, 0 ≤ badH u v Bad B hBad_ne hB_ne c₀ ν κ θ) ∧
      (∀ θ : UnitAddCircle, badH u v Bad B hBad_ne hB_ne c₀ ν κ θ ≤ 1) := by
  let X := uniformFinsetPMF Bad hBad_ne
  let Y := uniformFinsetPMF B hB_ne
  have hX_sub : X.support ⊆ twoCube u v := uniformBad_support_subset hBad_sub hBad_ne
  have hY_sub : Y.support ⊆ pmOneCube n := uniformFinsetPMF_support_subset hB_ne hBsub
  have hX_sum1 : ∑ x ∈ twoCubeFinset u v, (X x).toReal = 1 := sum_twoCubeFinset_toReal_eq_one hX_sub
  have hY_sum1 : ∑ y ∈ pmOneFinset n, (Y y).toReal = 1 := sum_pmOneFinset_toReal_eq_one hY_sub
  have hgθ_cont : Continuous (badGTheta u v Bad B hBad_ne) := by
    refine continuous_finsetSum _ fun x _ ↦ continuous_const.mul ?_
    exact Continuous.norm (Continuous.div_const
      (continuous_finsetSum _ fun y _ ↦ (_root_.fourier _).continuous) _)
  have hgθ_nn : ∀ θ : UnitAddCircle, 0 ≤ badGTheta u v Bad B hBad_ne θ := fun θ ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  have hμ_le_int : μ ≤ ∫ θ : UnitAddCircle, badGTheta u v Bad B hBad_ne θ
      ∂AddCircle.haarAddCircle := by
    have hint_swap : ∫ θ : UnitAddCircle, badGTheta u v Bad B hBad_ne θ ∂AddCircle.haarAddCircle =
        ∑ x ∈ twoCubeFinset u v, (X x).toReal *
          ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
            ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖ := by
      dsimp only [badGTheta]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [integral_const_mul]
        congr 1
        exact (intervalIntegral_norm_eq_haarAddCircle B x).symm
      · intro x _
        have hc : Continuous fun θ : UnitAddCircle ↦
            (X x).toReal * ‖(∑ y ∈ B, _root_.fourier (dotProduct x y) θ) / (B.card : ℂ)‖ := by
          fun_prop
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hμ_sum : μ ≤ ∑ x ∈ twoCubeFinset u v, (X x).toReal *
        ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
          ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖ := by
      calc
        μ = ∑ x ∈ twoCubeFinset u v, (X x).toReal * μ := by rw [← Finset.sum_mul, hX_sum1, one_mul]
        _ ≤ ∑ x ∈ twoCubeFinset u v, (X x).toReal *
              ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
                ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖ := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            by_cases hx : x ∈ Bad
            · exact mul_le_mul_of_nonneg_left (hμ_le x hx) ENNReal.toReal_nonneg
            · have hx0 : (X x).toReal = 0 := by
                rw [uniformFinsetPMF_toReal hBad_ne x]
                simp [hx]
              rw [hx0, zero_mul, zero_mul]
    exact hμ_sum.trans_eq hint_swap.symm
  have hjensen_outer :
      μ ^ ((1 + ν) ^ 2) ≤
        (∫ θ : UnitAddCircle, (badGTheta u v Bad B hBad_ne θ) ^ (1 + ν)
          ∂AddCircle.haarAddCircle) ^ (1 + ν) := by
    have h1 : μ ^ (1 + ν) ≤
        (∫ θ : UnitAddCircle, badGTheta u v Bad B hBad_ne θ ∂AddCircle.haarAddCircle) ^ (1 + ν) :=
      Real.rpow_le_rpow hμ0 hμ_le_int (by positivity)
    have h2 :
        (∫ θ : UnitAddCircle, badGTheta u v Bad B hBad_ne θ ∂AddCircle.haarAddCircle) ^ (1 + ν) ≤
          ∫ θ : UnitAddCircle, (badGTheta u v Bad B hBad_ne θ) ^ (1 + ν)
            ∂AddCircle.haarAddCircle :=
      rpow_integral_haar_le hgθ_cont hgθ_nn (by linarith)
    have h3 : (μ ^ (1 + ν)) ^ (1 + ν) ≤
        (∫ θ : UnitAddCircle, (badGTheta u v Bad B hBad_ne θ) ^ (1 + ν)
          ∂AddCircle.haarAddCircle) ^ (1 + ν) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hμ0 _) (h1.trans h2) (by positivity)
    have hsq : (μ ^ (1 + ν)) ^ (1 + ν) = μ ^ ((1 + ν) ^ 2) := by
      rw [← Real.rpow_mul hμ0]
      congr 1
      ring
    rwa [hsq] at h3
  have heq_t : Measurable fun θ : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable
  have hH_meas : Measurable (badH u v Bad B hBad_ne hB_ne c₀ ν κ) := by
    refine Finset.measurable_sum _ fun y _ ↦ Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun x _ ↦ Measurable.const_mul ?_ _
    refine Finset.measurable_prod _ fun j _ ↦ Measurable.const_sub ?_ _
    refine Measurable.const_mul ?_ _
    refine (Real.continuous_sin.measurable.comp ?_).pow_const 2
    have h1 : Measurable fun θ : UnitAddCircle ↦
        condPhase Y (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ))
          (fun i ↦ (x i : ℝ)) j y :=
      (measurable_condPhase Y (fun i ↦ (x i : ℝ)) j y).comp (heq_t.const_mul (2 * Real.pi))
    have h2 : Measurable fun θ : UnitAddCircle ↦
        (x j : ℝ) * (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)) :=
      (heq_t.const_mul (2 * Real.pi)).const_mul (x j : ℝ)
    exact h1.add h2
  have hH_nn : ∀ θ : UnitAddCircle, 0 ≤ badH u v Bad B hBad_ne hB_ne c₀ ν κ θ := fun θ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hFinner_bounds θ y).1
  have hH_le1 : ∀ θ : UnitAddCircle, badH u v Bad B hBad_ne hB_ne c₀ ν κ θ ≤ 1 := fun θ ↦ by
    calc
      badH u v Bad B hBad_ne hB_ne c₀ ν κ θ ≤ ∑ y ∈ pmOneFinset n, (Y y).toReal * 1 :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hFinner_bounds θ y).2
            ENNReal.toReal_nonneg
      _ = 1 := by simpa [Y] using hY_sum1
  have hg_pow_int : Integrable (fun θ : UnitAddCircle ↦ (badGTheta u v Bad B hBad_ne θ) ^ (1 + ν))
      AddCircle.haarAddCircle := by
    have hc : Continuous fun θ : UnitAddCircle ↦ (badGTheta u v Bad B hBad_ne θ) ^ (1 + ν) :=
      continuous_iff_continuousAt.mpr fun θ ↦
        (Real.continuousAt_rpow_const (badGTheta u v Bad B hBad_ne θ) (1 + ν)
          (Or.inr (by linarith))).comp hgθ_cont.continuousAt
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hH_int : Integrable (badH u v Bad B hBad_ne hB_ne c₀ ν κ) AddCircle.haarAddCircle :=
    (integrable_const (1 : ℝ)).mono' hH_meas.aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (hH_nn θ)]
        exact hH_le1 θ)
  have h1 : ∫ θ : UnitAddCircle, (badGTheta u v Bad B hBad_ne θ) ^ (1 + ν)
        ∂AddCircle.haarAddCircle ≤
      ∫ θ : UnitAddCircle, badH u v Bad B hBad_ne hB_ne c₀ ν κ θ ∂AddCircle.haarAddCircle :=
    integral_mono hg_pow_int hH_int hinner_bd
  have hpow_h1 :
      (∫ θ : UnitAddCircle, (badGTheta u v Bad B hBad_ne θ) ^ (1 + ν)
          ∂AddCircle.haarAddCircle) ^ (1 + ν) ≤
        (∫ θ : UnitAddCircle, badH u v Bad B hBad_ne hB_ne c₀ ν κ θ
          ∂AddCircle.haarAddCircle) ^ (1 + ν) :=
    Real.rpow_le_rpow (integral_nonneg fun θ ↦ Real.rpow_nonneg (hgθ_nn θ) _) h1 (by positivity)
  exact ⟨hjensen_outer.trans hpow_h1, hH_meas, hH_nn, hH_le1⟩

private noncomputable def badPairExpTerm {n : ℕ} (u v : Fin n → ℤ)
    (Bad B : Finset (Fin n → ℤ)) (hBad : Bad.Nonempty) (hB : B.Nonempty)
    (c ν κ : ℝ) (x y : Fin n → ℤ) (θ : UnitAddCircle) : ℝ :=
  Real.exp (-c * ν * circleSinSum u v
    (twoCubeGoodG u v (uniformFinsetPMF Bad hBad) (uniformFinsetPMF B hB) κ x y) θ)

private lemma badPairExpTerm_def {n : ℕ} (u v : Fin n → ℤ)
    (Bad B : Finset (Fin n → ℤ)) (hBad : Bad.Nonempty) (hB : B.Nonempty)
    (c ν κ : ℝ) (x y : Fin n → ℤ) (θ : UnitAddCircle) :
    badPairExpTerm u v Bad B hBad hB c ν κ x y θ =
      Real.exp (-c * ν * circleSinSum u v
        (twoCubeGoodG u v (uniformFinsetPMF Bad hBad) (uniformFinsetPMF B hB) κ x y) θ) :=
  rfl

private noncomputable def badPairExpSum {n : ℕ} (u v : Fin n → ℤ)
    (Bad B : Finset (Fin n → ℤ)) (hBad : Bad.Nonempty) (hB : B.Nonempty)
    (c ν κ : ℝ) (θ : UnitAddCircle) : ℝ :=
  ∑ y ∈ pmOneFinset n, (uniformFinsetPMF B hB y).toReal *
    ∑ x ∈ twoCubeFinset u v, (uniformFinsetPMF Bad hBad x).toReal *
      badPairExpTerm u v Bad B hBad hB c ν κ x y θ

private lemma badPairExpSum_def {n : ℕ} (u v : Fin n → ℤ)
    (Bad B : Finset (Fin n → ℤ)) (hBad : Bad.Nonempty) (hB : B.Nonempty)
    (c ν κ : ℝ) (θ : UnitAddCircle) :
    badPairExpSum u v Bad B hBad hB c ν κ θ =
      ∑ y ∈ pmOneFinset n, (uniformFinsetPMF B hB y).toReal *
        ∑ x ∈ twoCubeFinset u v, (uniformFinsetPMF Bad hBad x).toReal *
          badPairExpTerm u v Bad B hBad hB c ν κ x y θ :=
  rfl

private lemma twoCube_H_pow_le_sum_exp {n : ℕ} {u v : Fin n → ℤ}
    (huv : ∀ j : Fin n, u j ≠ v j) {Bad B : Finset (Fin n → ℤ)}
    (hBad_sub : Bad ⊆ twoCubeFinset u v) (hBad_ne : Bad.Nonempty)
    (hBsub : B ⊆ pmOneFinset n) (hB_ne : B.Nonempty) {κ c₀ c ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hFinner_bounds : ∀ (θ : UnitAddCircle) (y : Fin n → ℤ),
      0 ≤ badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ y ∧
        badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ y ≤ 1)
    (htechU2 : ∀ (n' : ℕ) (ν' : ℝ), 0 < ν' → ν' ≤ 1 →
      ∀ (η : ℝ) (Y : PMF (Fin n' → ℤ)) (y : Fin n' → ℤ)
        (u' v' : Fin n' → ℤ), (∀ j : Fin n', u' j ≠ v' j) →
      ∀ (X : PMF (Fin n' → ℤ)), X.support ⊆ twoCube u' v' →
        (∑ x ∈ twoCubeFinset u' v', (X x).toReal *
            ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν' * Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y +
              (x j : ℝ) * η) ^ 2)) ^ (1 + ν') ≤
          ∑ x ∈ twoCubeFinset u' v', (X x).toReal *
            Real.exp (-c * ν' * ∑ j ∈ twoCubeGoodG u' v' X Y κ x y,
              Real.sin ((twoCubeDiff u' v' j : ℝ) * η) ^ 2))
    (θ : UnitAddCircle) :
    (badH u v Bad B hBad_ne hB_ne c₀ ν κ θ) ^ (1 + ν) ≤
      badPairExpSum u v Bad B hBad_ne hB_ne c ν κ θ := by
  let X := uniformFinsetPMF Bad hBad_ne
  let Y := uniformFinsetPMF B hB_ne
  have hX_sub : X.support ⊆ twoCube u v := uniformBad_support_subset hBad_sub hBad_ne
  have hY_sub : Y.support ⊆ pmOneCube n := uniformFinsetPMF_support_subset hB_ne hBsub
  have hY_sum1 : ∑ y ∈ pmOneFinset n, (Y y).toReal = 1 := sum_pmOneFinset_toReal_eq_one hY_sub
  have h3 : (badH u v Bad B hBad_ne hB_ne c₀ ν κ θ) ^ (1 + ν) ≤
      ∑ y ∈ pmOneFinset n, (Y y).toReal *
        (badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ y) ^ (1 + ν) := by
    rw [badH_def]
    exact Real.rpow_arith_mean_le_arith_mean_rpow (pmOneFinset n) (fun y ↦ (Y y).toReal)
      (badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ) (fun _ _ ↦ ENNReal.toReal_nonneg) hY_sum1
      (fun y _ ↦ (hFinner_bounds θ y).1) (by linarith)
  have hR_eq : ∀ (x y : Fin n → ℤ),
      Real.exp (-c * ν * ∑ j ∈ twoCubeGoodG u v X Y κ x y,
        Real.sin ((twoCubeDiff u v j : ℝ) *
          (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ))) ^ 2) =
        badPairExpTerm u v Bad B hBad_ne hB_ne c ν κ x y θ := by
    intro x y
    rw [badPairExpTerm_def]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let t : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)
    have ht_eq : (t : UnitAddCircle) = θ := AddCircle.coe_equivIoc
    change Real.sin ((twoCubeDiff u v j : ℝ) * (2 * Real.pi * t)) ^ 2 = _
    have harg : 2 * Real.pi * (twoCubeDiff u v j : ℝ) * t =
        (twoCubeDiff u v j : ℝ) * (2 * Real.pi * t) := by ring
    rw [← harg,
      ← Finset.sum_singleton (fun k ↦ Real.sin (2 * Real.pi * (twoCubeDiff u v k : ℝ) * t) ^ 2)
        j,
      ← circleSinSum_coe u v ({j} : Finset (Fin n)) t, ht_eq, circleSinSum_def,
      Finset.sum_singleton]
  have h4 : ∑ y ∈ pmOneFinset n, (Y y).toReal *
        (badFInner u v Bad B hBad_ne hB_ne c₀ ν κ θ y) ^ (1 + ν) ≤
      badPairExpSum u v Bad B hBad_ne hB_ne c ν κ θ := by
    rw [badPairExpSum_def]
    refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [badFInner_def]
    have hU2 := htechU2 n ν hν0 hν1 (2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 θ : ℝ)) Y y u v
      huv X hX_sub
    refine hU2.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [hR_eq x y]
  exact h3.trans h4

private lemma twoCube_H_rpow_le_badPairExp {n : ℕ} {u v : Fin n → ℤ}
    {Bad B : Finset (Fin n → ℤ)} (hBad_sub : Bad ⊆ twoCubeFinset u v) (hBad_ne : Bad.Nonempty)
    (hBsub : B ⊆ pmOneFinset n) (hB_ne : B.Nonempty) {κ c₀ c ν : ℝ} (hν0 : 0 < ν)
    (hH_meas : Measurable (badH u v Bad B hBad_ne hB_ne c₀ ν κ))
    (hH_nn : ∀ θ : UnitAddCircle, 0 ≤ badH u v Bad B hBad_ne hB_ne c₀ ν κ θ)
    (hH_le1 : ∀ θ : UnitAddCircle, badH u v Bad B hBad_ne hB_ne c₀ ν κ θ ≤ 1)
    (hpow_bd : ∀ θ : UnitAddCircle,
      (badH u v Bad B hBad_ne hB_ne c₀ ν κ θ) ^ (1 + ν) ≤
        badPairExpSum u v Bad B hBad_ne hB_ne c ν κ θ) :
    (∫ θ : UnitAddCircle, badH u v Bad B hBad_ne hB_ne c₀ ν κ θ
        ∂AddCircle.haarAddCircle) ^ (1 + ν) ≤
      ∑ y ∈ B, (B.card : ℝ)⁻¹ * ∑ x ∈ Bad, (Bad.card : ℝ)⁻¹ *
        badPairExp u v Bad B hBad_ne hB_ne c ν κ x y := by
  have hH_pow_int : Integrable (fun θ : UnitAddCircle ↦
      (badH u v Bad B hBad_ne hB_ne c₀ ν κ θ) ^ (1 + ν)) AddCircle.haarAddCircle :=
    (integrable_const (1 : ℝ)).mono' (hH_meas.pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hH_nn θ) _)]
        exact Real.rpow_le_one (hH_nn θ) (hH_le1 θ) (by linarith))
  have h2 : (∫ θ : UnitAddCircle, badH u v Bad B hBad_ne hB_ne c₀ ν κ θ
        ∂AddCircle.haarAddCircle) ^ (1 + ν) ≤
      ∫ θ : UnitAddCircle, (badH u v Bad B hBad_ne hB_ne c₀ ν κ θ) ^ (1 + ν)
        ∂AddCircle.haarAddCircle :=
    rpow_integral_haar_le_of_measurable hH_meas hH_nn hH_le1 (by linarith)
  have hR_int : ∀ x y : Fin n → ℤ,
      Integrable (badPairExpTerm u v Bad B hBad_ne hB_ne c ν κ x y) AddCircle.haarAddCircle :=
    fun x y ↦ (Real.continuous_exp.comp (continuous_const.mul
      (continuous_circleSinSum u v _))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hinner_int : ∀ y : Fin n → ℤ,
      Integrable (fun θ : UnitAddCircle ↦ ∑ x ∈ twoCubeFinset u v,
        (uniformFinsetPMF Bad hBad_ne x).toReal *
          badPairExpTerm u v Bad B hBad_ne hB_ne c ν κ x y θ) AddCircle.haarAddCircle :=
    fun y ↦ integrable_finsetSum (twoCubeFinset u v) fun x _ ↦ (hR_int x y).const_mul _
  have hsum_R_int :
      Integrable (badPairExpSum u v Bad B hBad_ne hB_ne c ν κ) AddCircle.haarAddCircle := by
    have hfun : badPairExpSum u v Bad B hBad_ne hB_ne c ν κ = fun θ : UnitAddCircle ↦
        ∑ y ∈ pmOneFinset n, (uniformFinsetPMF B hB_ne y).toReal *
          ∑ x ∈ twoCubeFinset u v, (uniformFinsetPMF Bad hBad_ne x).toReal *
            badPairExpTerm u v Bad B hBad_ne hB_ne c ν κ x y θ := rfl
    rw [hfun]
    exact integrable_finsetSum (pmOneFinset n) fun y _ ↦ (hinner_int y).const_mul _
  have hmono_int :
      ∫ θ : UnitAddCircle, (badH u v Bad B hBad_ne hB_ne c₀ ν κ θ) ^ (1 + ν)
          ∂AddCircle.haarAddCircle ≤
        ∫ θ : UnitAddCircle, badPairExpSum u v Bad B hBad_ne hB_ne c ν κ θ
          ∂AddCircle.haarAddCircle :=
    integral_mono hH_pow_int hsum_R_int hpow_bd
  have hswap_int :
      ∫ θ : UnitAddCircle, badPairExpSum u v Bad B hBad_ne hB_ne c ν κ θ
          ∂AddCircle.haarAddCircle =
        ∑ y ∈ pmOneFinset n, (uniformFinsetPMF B hB_ne y).toReal *
          ∑ x ∈ twoCubeFinset u v, (uniformFinsetPMF Bad hBad_ne x).toReal *
            badPairExp u v Bad B hBad_ne hB_ne c ν κ x y := by
    simp_rw [badPairExpSum_def]
    rw [integral_finsetSum (pmOneFinset n) fun y _ ↦ (hinner_int y).const_mul _]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_const_mul,
      integral_finsetSum (twoCubeFinset u v) fun x _ ↦ (hR_int x y).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_const_mul]
    congr 1
  have hsum_rewrite :
      ∑ y ∈ pmOneFinset n, (uniformFinsetPMF B hB_ne y).toReal *
          ∑ x ∈ twoCubeFinset u v, (uniformFinsetPMF Bad hBad_ne x).toReal *
            badPairExp u v Bad B hBad_ne hB_ne c ν κ x y =
        ∑ y ∈ B, (B.card : ℝ)⁻¹ * ∑ x ∈ Bad, (Bad.card : ℝ)⁻¹ *
          badPairExp u v Bad B hBad_ne hB_ne c ν κ x y := by
    have hY_sub_sum : ∀ f : (Fin n → ℤ) → ℝ,
        ∑ y ∈ pmOneFinset n, (uniformFinsetPMF B hB_ne y).toReal * f y =
          ∑ y ∈ B, (B.card : ℝ)⁻¹ * f y := by
      intro f
      rw [← Finset.sum_subset hBsub]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [uniformFinsetPMF_toReal hB_ne y]
        simp [hy]
      · intro y _ hyB
        rw [uniformFinsetPMF_toReal hB_ne y]
        simp [hyB]
    rw [hY_sub_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    rw [← Finset.sum_subset hBad_sub]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [uniformFinsetPMF_toReal hBad_ne x]
      simp [hx]
    · intro x _ hxBad
      rw [uniformFinsetPMF_toReal hBad_ne x]
      simp [hxBad]
  exact ((h2.trans hmono_int).trans_eq hswap_int).trans_eq hsum_rewrite

private lemma twoCube_jensen_exp_bound {n : ℕ} {u v : Fin n → ℤ} (huv : ∀ j : Fin n, u j ≠ v j)
    {Bad B : Finset (Fin n → ℤ)} (hBad_sub : Bad ⊆ twoCubeFinset u v) (hBad_ne : Bad.Nonempty)
    (hBsub : B ⊆ pmOneFinset n) (hB_ne : B.Nonempty) {κ c₀ c μ ν : ℝ} (hc₀0 : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (_hc0 : 0 < c) (hμ0 : 0 ≤ μ) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hμ_le : ∀ x ∈ Bad, μ ≤
      ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
        ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖)
    (htechU : ∀ (n' : ℕ) (ν' : ℝ), 0 < ν' → ν' ≤ 1 →
      ∀ (η : ℝ) (x : Fin n' → ℝ) (Y : PMF (Fin n' → ℤ)),
        Y.support ⊆ pmOneCube n' →
        ‖∑ y ∈ pmOneFinset n', ((Y y).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner x y)‖ ^ (1 + ν') ≤
          ∑ y ∈ pmOneFinset n', (Y y).toReal *
            ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν' * Real.sin (condPhase Y η x j y + x j * η) ^ 2))
    (htechU2 : ∀ (n' : ℕ) (ν' : ℝ), 0 < ν' → ν' ≤ 1 →
      ∀ (η : ℝ) (Y : PMF (Fin n' → ℤ)) (y : Fin n' → ℤ)
        (u' v' : Fin n' → ℤ), (∀ j : Fin n', u' j ≠ v' j) →
      ∀ (X : PMF (Fin n' → ℤ)), X.support ⊆ twoCube u' v' →
        (∑ x ∈ twoCubeFinset u' v', (X x).toReal *
            ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν' * Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y +
              (x j : ℝ) * η) ^ 2)) ^ (1 + ν') ≤
          ∑ x ∈ twoCubeFinset u' v', (X x).toReal *
            Real.exp (-c * ν' * ∑ j ∈ twoCubeGoodG u' v' X Y κ x y,
              Real.sin ((twoCubeDiff u' v' j : ℝ) * η) ^ 2)) :
    μ ^ ((1 + ν) ^ 2) ≤
      ∑ y ∈ B, (B.card : ℝ)⁻¹ * ∑ x ∈ Bad, (Bad.card : ℝ)⁻¹ *
        badPairExp u v Bad B hBad_ne hB_ne c ν κ x y := by
  obtain ⟨hinner_bd, hFinner_bounds⟩ :=
    twoCube_inner_rpow_le hBad_sub hBad_ne hBsub hB_ne hc₀0 hc₀1 hν0 hν1 htechU
  obtain ⟨hmu_H, hH_meas, hH_nn, hH_le1⟩ :=
    twoCube_mu_rpow_le_integral_H hBad_sub hBad_ne hBsub hB_ne hμ0 hν0 hμ_le
      hinner_bd hFinner_bounds
  exact hmu_H.trans (twoCube_H_rpow_le_badPairExp hBad_sub hBad_ne hBsub hB_ne hν0
    hH_meas hH_nn hH_le1
    (twoCube_H_pow_le_sum_exp huv hBad_sub hBad_ne hBsub hB_ne hν0 hν1 hFinner_bounds htechU2))

private lemma badPairExp_double_sum_le {n : ℕ} {u v : Fin n → ℤ}
    (huv : ∀ j : Fin n, u j ≠ v j) {Bad B : Finset (Fin n → ℤ)}
    (hBad_ne : Bad.Nonempty) (hB_ne : B.Nonempty)
    {α β δ lam κ c ν : ℝ} (hlam : 0 < lam) (hn : 0 < n) (hc : 0 < c) (hν : 0 < ν)
    (h7lam : 7 * lam ≤ δ) (hαβ : 1 + δ < α + β)
    (hBX_le : ((Bad.filter fun x ↦
      ((revGoodJ u v (uniformFinsetPMF Bad hBad_ne) κ x).card : ℝ) ≤
        (n : ℝ) * (α - 3 * lam)).card : ℝ) ≤ (2 : ℝ) ^ (-(2 * lam * n)) * (Bad.card : ℝ))
    (hBY_le : ((B.filter fun y ↦
      ((goodJ (uniformFinsetPMF B hB_ne) κ y).card : ℝ) ≤
        (n : ℝ) * (β - 3 * lam)).card : ℝ) ≤ (2 : ℝ) ^ (-(2 * lam * n)) * (B.card : ℝ))
    (ℓ : ℕ+) :
    ∑ y ∈ B, (B.card : ℝ)⁻¹ * ∑ x ∈ Bad, (Bad.card : ℝ)⁻¹ *
        badPairExp u v Bad B hBad_ne hB_ne c ν κ x y ≤
      2 * (2 : ℝ) ^ (-(2 * lam * n)) + Real.exp (-(c * ν * lam * (n : ℝ) / 4)) +
        4 * (twoCubeCollisionCount u v ℓ : ℝ) /
          (Real.sqrt (c * ν) * ((lam * (n : ℝ)) ^ (2 * (ℓ : ℕ)) *
            Real.sqrt (lam * (n : ℝ)))) := by
  let BadX_J := Bad.filter fun x ↦
    ((revGoodJ u v (uniformFinsetPMF Bad hBad_ne) κ x).card : ℝ) ≤ (n : ℝ) * (α - 3 * lam)
  let BadY_J := B.filter fun y ↦
    ((goodJ (uniformFinsetPMF B hB_ne) κ y).card : ℝ) ≤ (n : ℝ) * (β - 3 * lam)
  let K := 4 * (twoCubeCollisionCount u v ℓ : ℝ) /
    (Real.sqrt (c * ν) * ((lam * (n : ℝ)) ^ (2 * (ℓ : ℕ)) * Real.sqrt (lam * (n : ℝ))))
  have hBad_posR : (0 : ℝ) < Bad.card := Nat.cast_pos.mpr hBad_ne.card_pos
  have hB_posR : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB_ne.card_pos
  have hpt_bound : ∀ y ∈ B, ∀ x ∈ Bad,
      badPairExp u v Bad B hBad_ne hB_ne c ν κ x y ≤
        (if x ∈ BadX_J then (1 : ℝ) else 0) + (if y ∈ BadY_J then (1 : ℝ) else 0) +
          (Real.exp (-(c * ν * lam * (n : ℝ) / 4)) + K) := by
    intro y hyB x hxBad
    by_cases hxJ : x ∈ BadX_J
    · have h1 := badPairExp_le_one u v Bad B hBad_ne hB_ne hc hν κ x y
      have h2 : 0 ≤ (if y ∈ BadY_J then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h3 : 0 ≤ Real.exp (-(c * ν * lam * (n : ℝ) / 4)) + K := by dsimp [K]; positivity
      simp only [hxJ, ↓reduceIte]
      linarith
    · by_cases hyJ : y ∈ BadY_J
      · have h1 := badPairExp_le_one u v Bad B hBad_ne hB_ne hc hν κ x y
        have h2 : 0 ≤ (if x ∈ BadX_J then (1 : ℝ) else 0) := by
          simp only [hxJ, ↓reduceIte]
          norm_num
        have h3 : 0 ≤ Real.exp (-(c * ν * lam * (n : ℝ) / 4)) + K := by dsimp [K]; positivity
        simp only [hyJ, ↓reduceIte]
        linarith
      · have hx_gt : (n : ℝ) * (α - 3 * lam) <
            ((revGoodJ u v (uniformFinsetPMF Bad hBad_ne) κ x).card : ℝ) := by
          rw [Finset.mem_filter, not_and, not_le] at hxJ
          exact hxJ hxBad
        have hy_gt : (n : ℝ) * (β - 3 * lam) <
            ((goodJ (uniformFinsetPMF B hB_ne) κ y).card : ℝ) := by
          rw [Finset.mem_filter, not_and, not_le] at hyJ
          exact hyJ hyB
        have hG := twoCubeGoodG_card_ge hBad_ne hB_ne hn h7lam hαβ hx_gt hy_gt
        have hgood := badPairExp_good_le huv hBad_ne hB_ne hlam hn hc hν hG ℓ
        have h1 : 0 ≤ (if x ∈ BadX_J then (1 : ℝ) else 0) := by
          simp only [hxJ, ↓reduceIte]
          norm_num
        have h2 : 0 ≤ (if y ∈ BadY_J then (1 : ℝ) else 0) := by
          simp only [hyJ, ↓reduceIte]
          norm_num
        linarith
  have hstep1 :
      ∑ y ∈ B, (B.card : ℝ)⁻¹ * ∑ x ∈ Bad, (Bad.card : ℝ)⁻¹ *
          badPairExp u v Bad B hBad_ne hB_ne c ν κ x y ≤
        ∑ y ∈ B, (B.card : ℝ)⁻¹ * ∑ x ∈ Bad, (Bad.card : ℝ)⁻¹ *
          ((if x ∈ BadX_J then (1 : ℝ) else 0) + (if y ∈ BadY_J then (1 : ℝ) else 0) +
            (Real.exp (-(c * ν * lam * (n : ℝ) / 4)) + K)) :=
    Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hpt_bound y hy x hx)
        (by positivity)) (by positivity)
  have hinner_eval : ∀ y ∈ B,
      ∑ x ∈ Bad, (Bad.card : ℝ)⁻¹ *
        ((if x ∈ BadX_J then (1 : ℝ) else 0) + (if y ∈ BadY_J then (1 : ℝ) else 0) +
          (Real.exp (-(c * ν * lam * (n : ℝ) / 4)) + K)) =
        (BadX_J.card : ℝ) / (Bad.card : ℝ) +
          ((if y ∈ BadY_J then (1 : ℝ) else 0) +
            (Real.exp (-(c * ν * lam * (n : ℝ) / 4)) + K)) := by
    intro y _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsub_BX : Bad.filter (· ∈ BadX_J) = BadX_J := by
      ext x
      simp only [Finset.mem_filter, BadX_J, and_iff_right_iff_imp]
      exact fun h ↦ h.1
    rw [Finset.sum_boole, hsub_BX, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hBad_posR.ne', one_mul, ← mul_assoc,
      inv_mul_cancel₀ hBad_posR.ne', one_mul, mul_comm (Bad.card : ℝ)⁻¹ (BadX_J.card : ℝ),
      ← div_eq_mul_inv (BadX_J.card : ℝ) (Bad.card : ℝ)]
    ring
  have hdouble_eq :
      ∑ y ∈ B, (B.card : ℝ)⁻¹ * ∑ x ∈ Bad, (Bad.card : ℝ)⁻¹ *
          ((if x ∈ BadX_J then (1 : ℝ) else 0) + (if y ∈ BadY_J then (1 : ℝ) else 0) +
            (Real.exp (-(c * ν * lam * (n : ℝ) / 4)) + K)) =
        (BadX_J.card : ℝ) / (Bad.card : ℝ) + (BadY_J.card : ℝ) / (B.card : ℝ) +
          (Real.exp (-(c * ν * lam * (n : ℝ) / 4)) + K) := by
    have hsum_eval :
        ∑ y ∈ B, (B.card : ℝ)⁻¹ * ∑ x ∈ Bad, (Bad.card : ℝ)⁻¹ *
            ((if x ∈ BadX_J then (1 : ℝ) else 0) + (if y ∈ BadY_J then (1 : ℝ) else 0) +
              (Real.exp (-(c * ν * lam * (n : ℝ) / 4)) + K)) =
          ∑ y ∈ B, (B.card : ℝ)⁻¹ *
            ((BadX_J.card : ℝ) / (Bad.card : ℝ) +
              ((if y ∈ BadY_J then (1 : ℝ) else 0) +
                (Real.exp (-(c * ν * lam * (n : ℝ) / 4)) + K))) :=
      Finset.sum_congr rfl fun y hy ↦ congrArg ((B.card : ℝ)⁻¹ * ·) (hinner_eval y hy)
    rw [hsum_eval, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsub_BY : B.filter (· ∈ BadY_J) = BadY_J := by
      ext y
      simp only [Finset.mem_filter, BadY_J, and_iff_right_iff_imp]
      exact fun h ↦ h.1
    rw [Finset.sum_boole, hsub_BY, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hB_posR.ne', one_mul, ← mul_assoc,
      inv_mul_cancel₀ hB_posR.ne', one_mul, mul_comm (B.card : ℝ)⁻¹ (BadY_J.card : ℝ),
      ← div_eq_mul_inv (BadY_J.card : ℝ) (B.card : ℝ)]
    ring
  have hBX_div : (BadX_J.card : ℝ) / (Bad.card : ℝ) ≤ (2 : ℝ) ^ (-(2 * lam * n)) :=
    (div_le_iff₀ hBad_posR).mpr hBX_le
  have hBY_div : (BadY_J.card : ℝ) / (B.card : ℝ) ≤ (2 : ℝ) ^ (-(2 * lam * n)) :=
    (div_le_iff₀ hB_posR).mpr hBY_le
  linarith [hstep1, hdouble_eq, hBX_div, hBY_div]

private lemma twoCube_term_coeff_le {n : ℕ} (u v : Fin n → ℤ) (hn : 0 < n)
    {c lam ν C : ℝ} (hc0 : 0 < c) (hlam0 : 0 < lam) (hν0 : 0 < ν)
    (h3C : max 1 (200 / (Real.sqrt c * Real.sqrt lam)) / lam ^ 2 ≤ C) (ℓ : ℕ+) :
    4 * (twoCubeCollisionCount u v ℓ : ℝ) /
        (Real.sqrt (c * ν) * ((lam * (n : ℝ)) ^ (2 * (ℓ : ℕ)) * Real.sqrt (lam * (n : ℝ)))) ≤
      twoCubeTerm u v C ℓ / (50 * Real.sqrt ν) := by
  let A₀_const : ℝ := max 1 (200 / (Real.sqrt c * Real.sqrt lam))
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdenom_eq : Real.sqrt (c * ν) * ((lam * (n : ℝ)) ^ (2 * (ℓ : ℕ)) *
        Real.sqrt (lam * (n : ℝ))) =
      (Real.sqrt c * Real.sqrt lam * lam ^ (2 * (ℓ : ℕ))) *
        (Real.sqrt ν * (n : ℝ) ^ ((2 * (ℓ : ℕ) : ℝ) + 1 / 2)) := by
    rw [Real.sqrt_mul hc0.le, Real.sqrt_mul hlam0.le, mul_pow, Real.rpow_add hn_posR,
      show (2 * ((ℓ : ℕ) : ℝ)) = ((2 * (ℓ : ℕ) : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
    simp only [Real.sqrt_eq_rpow]
    ring
  have hcoeff_le : 50 * (4 / (Real.sqrt c * Real.sqrt lam * lam ^ (2 * (ℓ : ℕ)))) ≤
      C ^ (ℓ : ℕ) := by
    have h200 : 200 / (Real.sqrt c * Real.sqrt lam) ≤ A₀_const := le_max_right _ _
    have hA1 : 1 ≤ A₀_const := le_max_left _ _
    have hApow : 200 / (Real.sqrt c * Real.sqrt lam) ≤ A₀_const ^ (ℓ : ℕ) :=
      h200.trans (le_self_pow₀ hA1 ℓ.ne_zero)
    have hC_pow : (A₀_const / lam ^ 2) ^ (ℓ : ℕ) ≤ C ^ (ℓ : ℕ) :=
      pow_le_pow_left₀ (by positivity) h3C (ℓ : ℕ)
    calc
      50 * (4 / (Real.sqrt c * Real.sqrt lam * lam ^ (2 * (ℓ : ℕ))))
        = (200 / (Real.sqrt c * Real.sqrt lam)) * ((lam ^ 2) ^ (ℓ : ℕ))⁻¹ := by
            rw [← pow_mul, mul_comm 2 (ℓ : ℕ)]
            ring
      _ ≤ A₀_const ^ (ℓ : ℕ) * ((lam ^ 2) ^ (ℓ : ℕ))⁻¹ :=
            mul_le_mul_of_nonneg_right hApow (by positivity)
      _ = (A₀_const / lam ^ 2) ^ (ℓ : ℕ) := by rw [div_pow, div_eq_mul_inv]
      _ ≤ C ^ (ℓ : ℕ) := hC_pow
  have hfac_le : 4 / (Real.sqrt c * Real.sqrt lam * lam ^ (2 * (ℓ : ℕ))) ≤ C ^ (ℓ : ℕ) / 50 := by
    linarith
  have hterm_le :
      4 * (twoCubeCollisionCount u v ℓ : ℝ) /
          (Real.sqrt (c * ν) * ((lam * (n : ℝ)) ^ (2 * (ℓ : ℕ)) *
            Real.sqrt (lam * (n : ℝ)))) ≤
        (C ^ (ℓ : ℕ) * (twoCubeCollisionCount u v ℓ : ℝ) /
          (n : ℝ) ^ ((2 * (ℓ : ℕ) : ℝ) + 1 / 2)) / (50 * Real.sqrt ν) := by
    rw [hdenom_eq]
    have hr1 : 4 * (twoCubeCollisionCount u v ℓ : ℝ) /
          ((Real.sqrt c * Real.sqrt lam * lam ^ (2 * (ℓ : ℕ))) *
            (Real.sqrt ν * (n : ℝ) ^ ((2 * (ℓ : ℕ) : ℝ) + 1 / 2))) =
        (4 / (Real.sqrt c * Real.sqrt lam * lam ^ (2 * (ℓ : ℕ)))) *
          ((twoCubeCollisionCount u v ℓ : ℝ) /
            (Real.sqrt ν * (n : ℝ) ^ ((2 * (ℓ : ℕ) : ℝ) + 1 / 2))) := by
      ring
    have hr2 : (C ^ (ℓ : ℕ) * (twoCubeCollisionCount u v ℓ : ℝ) /
          (n : ℝ) ^ ((2 * (ℓ : ℕ) : ℝ) + 1 / 2)) / (50 * Real.sqrt ν) =
        (C ^ (ℓ : ℕ) / 50) * ((twoCubeCollisionCount u v ℓ : ℝ) /
          (Real.sqrt ν * (n : ℝ) ^ ((2 * (ℓ : ℕ) : ℝ) + 1 / 2))) := by
      ring
    rw [hr1, hr2]
    exact mul_le_mul_of_nonneg_right hfac_le (by positivity)
  refine hterm_le.trans ?_
  rw [twoCubeTerm_def]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)

private lemma intervalIntegral_norm_le_one {n : ℕ} {B : Finset (Fin n → ℤ)}
    (hB_posR : (0 : ℝ) < B.card) (x₀ : Fin n → ℤ) :
    ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
      ((dotProduct x₀ y : ℤ) : ℂ))) / (B.card : ℂ)‖ ≤ 1 := by
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
        ((dotProduct x₀ y : ℤ) : ℂ))) / (B.card : ℂ)‖ ≤ (1 : ℝ) := by
    intro θ _
    rw [norm_div, Complex.norm_natCast, div_le_one hB_posR]
    calc
      ‖∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ * ((dotProduct x₀ y : ℤ) : ℂ))‖
        ≤ ∑ y ∈ B, ‖Complex.exp (2 * Real.pi * Complex.I * θ *
            ((dotProduct x₀ y : ℤ) : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _y ∈ B, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have harg : 2 * Real.pi * Complex.I * θ * ((dotProduct x₀ y : ℤ) : ℂ) =
              ((2 * Real.pi * θ * ((dotProduct x₀ y : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
      _ = B.card := by simp
  have hc : Continuous fun θ : ℝ ↦
      ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
        ((dotProduct x₀ y : ℤ) : ℂ))) / (B.card : ℂ)‖ := by fun_prop
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hc.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) hpt
  simpa using hm

private lemma thm_mainTechU_contradiction {β δ lam κ c₀ c C : ℝ}
    (hlam0 : 0 < lam) (h7lam : 7 * lam ≤ δ)
    (hκ0 : 0 < κ) (hκ1 : κ < 1 / 2)
    (hp1 : 1 / Real.logb 2 (1 / κ) ≤ 1 / 2)
    (hHκ : InformationTheory.binEntropyBase2 (1 / Real.logb 2 (1 / κ)) = lam)
    (hc₀0 : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hc0 : 0 < c)
    (h1C : 1 / (lam * Real.log 2) ≤ C) (h2C : 8 / (c * lam) ≤ C)
    (h3C : max 1 (200 / (Real.sqrt c * Real.sqrt lam)) / lam ^ 2 ≤ C)
    (htechU : ∀ (n' : ℕ) (ν' : ℝ), 0 < ν' → ν' ≤ 1 →
      ∀ (η : ℝ) (x : Fin n' → ℝ) (Y : PMF (Fin n' → ℤ)),
        Y.support ⊆ pmOneCube n' →
        ‖∑ y ∈ pmOneFinset n', ((Y y).toReal : ℂ) *
            Complex.exp (Complex.I * η * realIntInner x y)‖ ^ (1 + ν') ≤
          ∑ y ∈ pmOneFinset n', (Y y).toReal *
            ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν' * Real.sin (condPhase Y η x j y + x j * η) ^ 2))
    (htechU2 : ∀ (n' : ℕ) (ν' : ℝ), 0 < ν' → ν' ≤ 1 →
      ∀ (η : ℝ) (Y : PMF (Fin n' → ℤ)) (y : Fin n' → ℤ)
        (u' v' : Fin n' → ℤ), (∀ j : Fin n', u' j ≠ v' j) →
      ∀ (X : PMF (Fin n' → ℤ)), X.support ⊆ twoCube u' v' →
        (∑ x ∈ twoCubeFinset u' v', (X x).toReal *
            ∏ j ∈ goodJ Y κ y, (1 - c₀ * ν' * Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y +
              (x j : ℝ) * η) ^ 2)) ^ (1 + ν') ≤
          ∑ x ∈ twoCubeFinset u' v', (X x).toReal *
            Real.exp (-c * ν' * ∑ j ∈ twoCubeGoodG u' v' X Y κ x y,
              Real.sin ((twoCubeDiff u' v' j : ℝ) * η) ^ 2))
    {n : ℕ} {u v : Fin n → ℤ} (huv : ∀ j : Fin n, u j ≠ v j)
    {B : Finset (Fin n → ℤ)} (hBsub : B ⊆ pmOneFinset n)
    (hBcard : (2 : ℝ) ^ (β * (n : ℝ)) ≤ (B.card : ℝ))
    {Bad : Finset (Fin n → ℤ)} (hBad_sub : Bad ⊆ twoCubeFinset u v)
    (hlt : (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)) < (Bad.card : ℝ))
    (hBad_mu : ∀ x ∈ Bad, twoCubeMu u v C <
      ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
        ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖) : False := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos one_pos (mul_pos hlam0 hlog2_pos)) h1C
  have hBad_posR : (0 : ℝ) < Bad.card := lt_of_lt_of_le (by positivity) hlt.le
  have hBad_ne : Bad.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hBad_posR)
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    have hcard_le : Bad.card ≤ (twoCubeFinset u v).card := Finset.card_le_card hBad_sub
    rw [card_twoCubeFinset_of_ne huv, pow_zero] at hcard_le
    have h1 : (Bad.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
    simp at hlt
    linarith
  have hB_posR : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hBcard
  have hB_ne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hB_posR)
  let F_avg : (Fin n → ℤ) → ℝ := fun x ↦
    ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
      ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖
  let α_t : ℝ := Bad.inf' hBad_ne F_avg
  have hmu_lt_α : twoCubeMu u v C < α_t := (Finset.lt_inf'_iff hBad_ne).mpr fun x hx ↦ hBad_mu x hx
  have hα_le1 : α_t ≤ 1 := by
    obtain ⟨x₀, hx₀⟩ := hBad_ne
    exact (Finset.inf'_le F_avg hx₀).trans (intervalIntegral_norm_le_one hB_posR x₀)
  obtain ⟨μ, hμ_Icc, hμ_lt_α, ν, hν_Ioc, hcond⟩ := exists_cond_of_twoCubeMu_lt hmu_lt_α hα_le1
  have hν0 : 0 < ν := hν_Ioc.1
  have hν1 : ν ≤ 1 := hν_Ioc.2
  have hμ_le : ∀ x ∈ Bad, μ ≤ F_avg x := fun x hx ↦
    hμ_lt_α.le.trans (Finset.inf'_le F_avg hx)
  have hexp_bd := twoCube_jensen_exp_bound huv hBad_sub hBad_ne hBsub hB_ne
    hc₀0 hc₀1 hc0 hμ_Icc.1 hν0 hν1 hμ_le htechU htechU2
  let α : ℝ := Real.logb 2 (Bad.card : ℝ) / (n : ℝ)
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hBad_rpow : (2 : ℝ) ^ (α * (n : ℝ)) = (Bad.card : ℝ) := by
    have hmul : α * (n : ℝ) = Real.logb 2 (Bad.card : ℝ) := div_mul_cancel₀ _ hn_posR.ne'
    rw [hmul, Real.rpow_logb (by norm_num) (by norm_num) hBad_posR]
  have hαβ_gt : 1 + δ < α + β := by
    have hexp_lt : (1 - β + δ) * (n : ℝ) < α * (n : ℝ) :=
      ((Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
        (hlt.trans_eq hBad_rpow.symm)).trans_eq' (mul_comm (n : ℝ) (1 - β + δ))
    have h1 : 1 - β + δ < α := (mul_lt_mul_iff_left₀ hn_posR).mp hexp_lt
    linarith
  have hBadXJ_le :
      ((Bad.filter fun x ↦
          ((revGoodJ u v (uniformFinsetPMF Bad hBad_ne) κ x).card : ℝ) ≤
            (n : ℝ) * (α - 3 * lam)).card : ℝ) ≤
        (2 : ℝ) ^ (-(2 * lam * n)) * (Bad.card : ℝ) := by
    have h1 := card_badRevJ_le huv hBad_sub hBad_ne α hκ0 hκ1 hp1 hHκ
    have h2 : (2 : ℝ) ^ ((n : ℝ) * (α - 2 * lam)) =
        (2 : ℝ) ^ (-(2 * lam * n)) * (2 : ℝ) ^ (α * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    exact h1.trans (h2.symm ▸ hBad_rpow.symm ▸ le_rfl)
  have hBadYJ_le :
      ((B.filter fun y ↦
          ((goodJ (uniformFinsetPMF B hB_ne) κ y).card : ℝ) ≤
            (n : ℝ) * (β - 3 * lam)).card : ℝ) ≤
        (2 : ℝ) ^ (-(2 * lam * n)) * (B.card : ℝ) := by
    have h1 := card_badJ_le hBsub hB_ne β hκ0 hκ1 hp1 hHκ
    have h2 : (2 : ℝ) ^ ((n : ℝ) * (β - 2 * lam)) =
        (2 : ℝ) ^ (-(2 * lam * n)) * (2 : ℝ) ^ (β * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    exact h1.trans (h2.symm ▸ mul_le_mul_of_nonneg_left hBcard (by positivity))
  have hterm1 : 2 * (2 : ℝ) ^ (-(2 * lam * n)) < 2 * Real.exp (-ν * (n : ℝ) / C) := by
    have h2exp : (2 : ℝ) ^ (-(2 * lam * n)) = Real.exp (-(2 * lam * Real.log 2 * (n : ℝ))) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      ring
    rw [h2exp]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
    have h1 : 1 / C ≤ lam * Real.log 2 :=
      (div_le_iff₀ hC_pos).mpr
        (((div_le_iff₀ (mul_pos hlam0 hlog2_pos)).mp h1C).trans_eq (mul_comm _ _))
    have hlt1 : ν * (n : ℝ) / C ≤ (n : ℝ) * (1 / C) := by
      have hmul : ν * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hν1 hn_posR.le
      calc
        ν * (n : ℝ) / C ≤ (1 * (n : ℝ)) / C := div_le_div_of_nonneg_right hmul hC_pos.le
        _ = (n : ℝ) * (1 / C) := by ring
    have hlt2 : (n : ℝ) * (1 / C) ≤ lam * Real.log 2 * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left h1 hn_posR.le).trans_eq (by ring)
    have hlt3 : lam * Real.log 2 * (n : ℝ) < 2 * lam * Real.log 2 * (n : ℝ) := by
      have hpos : 0 < lam * Real.log 2 * (n : ℝ) := mul_pos (mul_pos hlam0 hlog2_pos) hn_posR
      linarith
    rw [neg_mul, neg_div]
    linarith
  have hterm2 : Real.exp (-(c * ν * lam * (n : ℝ) / 4)) < Real.exp (-ν * (n : ℝ) / C) := by
    refine Real.exp_lt_exp.mpr ?_
    have h1 : 1 / C ≤ c * lam / 8 := by
      rw [div_le_div_iff₀ hC_pos (by norm_num : (0 : ℝ) < 8)]
      have h2 := (div_le_iff₀ (mul_pos hc0 hlam0)).mp h2C
      linarith
    have hlt1 : ν * (n : ℝ) / C ≤ c * ν * lam * (n : ℝ) / 8 := by
      calc
        ν * (n : ℝ) / C = (ν * (n : ℝ)) * (1 / C) := by ring
        _ ≤ (ν * (n : ℝ)) * (c * lam / 8) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c * ν * lam * (n : ℝ) / 8 := by ring
    have hpos_t : 0 < c * ν * lam * (n : ℝ) / 8 := by positivity
    rw [neg_mul, neg_div]
    linarith
  let gap : ℝ := 3 * Real.exp (-ν * (n : ℝ) / C) -
    (2 * (2 : ℝ) ^ (-(2 * lam * n)) + Real.exp (-(c * ν * lam * (n : ℝ) / 4)))
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  have hall_ell : ∀ ℓ : ℕ+,
      (50 * Real.sqrt ν) * (μ ^ ((1 + ν) ^ 2) + gap - 3 * Real.exp (-ν * (n : ℝ) / C)) ≤
        twoCubeTerm u v C ℓ := by
    intro ℓ
    have hdbl := badPairExp_double_sum_le huv hBad_ne hB_ne hlam0 hn_pos hc0 hν0 h7lam
      hαβ_gt hBadXJ_le hBadYJ_le ℓ
    have hK := twoCube_term_coeff_le u v hn_pos hc0 hlam0 hν0 h3C ℓ
    have h50pos : 0 < 50 * Real.sqrt ν := by positivity
    rw [← le_div_iff₀' h50pos]
    linarith [hexp_bd, hdbl, hK]
  have hrate_ge :
      (50 * Real.sqrt ν) * (μ ^ ((1 + ν) ^ 2) + gap - 3 * Real.exp (-ν * (n : ℝ) / C)) ≤
        twoCubeRate u v C := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨ℓ, rfl⟩
    exact hall_ell ℓ
  have h50pos : 0 < 50 * Real.sqrt ν := by positivity
  have hcontr : μ ^ ((1 + ν) ^ 2) + gap ≤
      3 * Real.exp (-ν * (n : ℝ) / C) + twoCubeRate u v C / (50 * Real.sqrt ν) := by
    have hdiv := (le_div_iff₀' h50pos).mpr hrate_ge
    linarith
  rw [twoCubeMuCond_def] at hcond
  linarith

/-- **General two-cube Fourier decay theorem (Theorem 8)**: for every `δ > 0` and `β : ℝ`,
there exists `C > 0` such that for any non-degenerate integer two-cube `A = twoCube u v ⊆ ℤ^n`
(`∀ j, u j ≠ v j`) and any `B ⊆ pmOneFinset n` with `2^{β n} ≤ |B|`, all but at most
`2^{n(1 - β + δ)}` directions `x ∈ A` satisfy
`E_θ[‖E_{Y ∈ B}[exp(2π i θ ⟨x, Y⟩)]‖] ≤ μ_C(A)`. -/
theorem thm_mainTechU (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u v : Fin n → ℤ), (∀ j : Fin n, u j ≠ v j) →
      ∀ (B : Finset (Fin n → ℤ)),
        B ⊆ pmOneFinset n → (2 : ℝ) ^ (β * (n : ℝ)) ≤ (B.card : ℝ) →
        ((({x ∈ twoCube u v | twoCubeMu u v C <
            ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
              ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖}).ncard : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)) := by
  classical
  let lam : ℝ := min 1 (δ / 7)
  have hlam0 : 0 < lam := lt_min one_pos (by linarith)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have h7lam : 7 * lam ≤ δ := by
    have : lam ≤ δ / 7 := min_le_right _ _
    linarith
  obtain ⟨κ, τ, hκ0, _, hκ1, _, _, _, hp1, hHκ, _⟩ := exists_kappa_tau_of_lambda hlam0 hlam1
  obtain ⟨c₀, hc₀0, hc₀1, htechU⟩ := lemma_techU hκ0
  obtain ⟨c, hc0, htechU2⟩ := lemma_techU2 hκ0 hc₀0 hc₀1
  let A₀_const : ℝ := max 1 (200 / (Real.sqrt c * Real.sqrt lam))
  let C : ℝ := max (1 / (lam * Real.log 2)) (max (8 / (c * lam)) (A₀_const / lam ^ 2))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (div_pos one_pos (mul_pos hlam0 hlog2_pos)) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n u v huv B hBsub hBcard ↦ ?_⟩
  let Bad := (twoCubeFinset u v).filter fun x ↦
    twoCubeMu u v C < ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
      ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖
  have hBad_ncard :
      (({x ∈ twoCube u v | twoCubeMu u v C <
          ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
            ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖}).ncard : ℕ) = Bad.card := by
    have heq : {x ∈ twoCube u v | twoCubeMu u v C <
        ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
          ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖} = (Bad : Set (Fin n → ℤ)) := by
      ext x
      simp [Bad]
    rw [heq, Set.ncard_coe_finset]
  rw [hBad_ncard]
  by_contra hlt
  push Not at hlt
  exact thm_mainTechU_contradiction hlam0 h7lam hκ0 hκ1 hp1 hHκ hc₀0 hc₀1 hc0
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) htechU htechU2 huv hBsub hBcard
    (Finset.filter_subset _ _) hlt fun x hx ↦ (Finset.mem_filter.mp hx).2

end GeneralTwoCubeFourierTheorem

end Papers.arxiv_1811_06510
