module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat,
   "A new construction of the degree of maximal monotone maps", arXiv:1805.07335 (v2),
   https://arxiv.org/abs/1805.07335. Dedicated to the public domain (2018) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_1805_07335.HomotopyInvariance

import PaperLib.Analysis.NormedSpace.DualityMap
import PaperLib.Analysis.NormedSpace.UniformSmoothness
import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Maximal Monotonicity of Duality Regularizations and Affine Duality Homotopies

Perturbation and homotopy results for Section 3 of Mohammad Niksirat (`arXiv:1805.07335v2`):

1. **Surjectivity and maximal monotonicity of $T + \varepsilon J$**
   (`surjective_perturbDuality_of_isMaximalMonotoneOnSpace`,
   `isMaximalMonotoneOnSpace_perturbDuality`): for any maximal monotone operator
   $T : X \to 2^{X^*}$ on a reflexive, uniformly convex and uniformly smooth real Banach space $X$
   and every $\varepsilon > 0$, the regularized operator $T^\varepsilon = T + \varepsilon J$ is
   surjective onto $X^*$ and maximal monotone on $X$ (without requiring `IsBoundedMap T` or
   separability).
2. **Affine duality homotopy admissibility** (`affineDualityHomotopy`,
   `isAdmissibleMonotoneHomotopy_affineDuality`): admissibility of
   $h(t, x) = (1 - t) T(x) + t \{J(x)\}$ on $t \in [0, 1]$ whenever
   $0 \notin \mathrm{cl}\, h([0, 1] \times \partial D)$ (without requiring `IsBoundedMap T`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.07335v2`), Section 3:
- Theorem 3.1 (De Figueiredo, lines 488–528)
- Regularized operator $T + \varepsilon J$ and affine homotopy $(1 - t) T + t J$ (lines 508–523,
  583–612)
-/

public section

open Bornology Filter Function Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1805_07335

universe u

/-! ### Private weak-compactness, translation, and scaling helpers -/

section Helpers

/-- Sequential weak compactness of bounded sequences in a uniformly convex Banach space. -/
theorem exists_subseq_weak_uc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
    {u : ℕ → E} (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ (z : E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E z)) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := E)) (0 : E) R)
  obtain ⟨_, ⟨z, _, rfl⟩, φ, hφ, hlim⟩ := hseq fun k ↦ ⟨u k, hR (Set.mem_range_self k), rfl⟩
  exact ⟨z, φ, hφ, hlim⟩

/-- Weak sequential closedness of `Metric.closedBall 0 r` in a uniformly convex Banach space. -/
theorem weakLimit_mem_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
    {u : ℕ → E} {z : E} {r : ℝ} (hu : ∀ k, u k ∈ Metric.closedBall (0 : E) r)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E z))) :
    z ∈ Metric.closedBall (0 : E) r := by
  have hcomp := TauCeti.isCompact_toWeakSpace_closedBall
    (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := E)) (0 : E) r
  have hmem : toWeakSpace ℝ E z ∈ toWeakSpace ℝ E '' Metric.closedBall (0 : E) r :=
    hcomp.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ ⟨u k, hu k, rfl⟩)
  obtain ⟨w, hw, hw_eq⟩ := hmem
  have hzw : z = w := ((toWeakSpace ℝ E).injective hw_eq).symm
  rwa [hzw]

/-- Uniform continuity of `NormedSpace.dualityMap ℝ` on closed balls in a uniformly smooth real
Banach space. -/
theorem uniformContinuousOn_dualityMap_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace.IsUniformlySmooth E] (M : ℝ) :
    UniformContinuousOn (NormedSpace.dualityMap ℝ) (Metric.closedBall (0 : E) M) := by
  rw [Metric.uniformContinuousOn_iff]
  intro η hη
  rcases le_or_gt M 0 with hM | hM
  · refine ⟨1, zero_lt_one, fun x hx y hy _ ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hx hy
    have hx0 : x = 0 := norm_le_zero_iff.mp (hx.trans hM)
    have hy0 : y = 0 := norm_le_zero_iff.mp (hy.trans hM)
    simp [hx0, hy0, hη]
  · let δ₁ : ℝ := min (η / 8) 1
    have hδ₁ : 0 < δ₁ := lt_min (by linarith) zero_lt_one
    let κ : ℝ := η / (16 * (M + 1) ^ 2)
    have hκ : 0 < κ := div_pos hη (by positivity)
    obtain ⟨τ₀, hτ₀, hmod⟩ := (NormedSpace.isUniformlySmooth_iff (E := E)).mp
      (inferInstance : NormedSpace.IsUniformlySmooth E) κ hκ
    let τ : ℝ := min (τ₀ * δ₁ / 2) (min (η / (16 * (M + 1))) (1 / (κ + 1)))
    have hτ : 0 < τ :=
      lt_min (by positivity) (lt_min (div_pos hη (by positivity)) (by positivity))
    have hτ_le1 : τ ≤ 1 := by
      have h1 : τ ≤ 1 / (κ + 1) := (min_le_right _ _).trans (min_le_right _ _)
      exact h1.trans ((div_le_one (by positivity)).mpr (by linarith))
    let δ : ℝ := min δ₁ ((τ * η / 8) / (3 * M + 3))
    have hδ : 0 < δ := lt_min hδ₁ (div_pos (by positivity) (by positivity))
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [dist_eq_norm] at hxy ⊢
    by_cases hx_small : ‖x‖ ≤ δ₁
    · have hy_small : ‖y‖ ≤ 2 * δ₁ := by
        have h1 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
        rw [norm_sub_rev] at h1
        have hxy1 : ‖x - y‖ ≤ δ₁ := hxy.le.trans (min_le_left _ _)
        linarith
      calc
        ‖NormedSpace.dualityMap ℝ x - NormedSpace.dualityMap ℝ y‖ ≤
            ‖NormedSpace.dualityMap ℝ x‖ + ‖NormedSpace.dualityMap ℝ y‖ := norm_sub_le _ _
        _ = ‖x‖ + ‖y‖ := by rw [NormedSpace.norm_dualityMap, NormedSpace.norm_dualityMap]
        _ ≤ 3 * δ₁ := by linarith
        _ ≤ 3 * (η / 8) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
        _ < η := by linarith
    · push Not at hx_small
      obtain ⟨v, hv_norm, hv_ge⟩ :=
        StrongDual.exists_norm_le_one_re_ge
          (NormedSpace.dualityMap ℝ x - NormedSpace.dualityMap ℝ y) (by linarith : (0 : ℝ) < η / 8)
      simp only [RCLike.re_to_real] at hv_ge
      have hconv_step : ∀ (w z : E),
          ‖w‖ ^ 2 / 2 + NormedSpace.dualityMap ℝ w z ≤ ‖w + z‖ ^ 2 / 2 := by
        intro w z
        have h1 : NormedSpace.dualityMap ℝ w (w + z) =
            ‖w‖ ^ 2 + NormedSpace.dualityMap ℝ w z := by
          rw [map_add, NormedSpace.dualityMap_apply_self, RCLike.ofReal_real_eq_id, id_eq]
        have h2 : NormedSpace.dualityMap ℝ w (w + z) ≤ ‖w‖ * ‖w + z‖ := by
          have ha := (le_abs_self _).trans ((NormedSpace.dualityMap ℝ w).le_opNorm (w + z))
          rwa [NormedSpace.norm_dualityMap] at ha
        nlinarith [sq_nonneg (‖w‖ - ‖w + z‖)]
      have h1 := hconv_step x (τ • v)
      have h2 := hconv_step y (-(τ • v))
      rw [map_smul, smul_eq_mul] at h1
      rw [map_neg, map_smul, smul_eq_mul, ← sub_eq_add_neg] at h2
      have hx_pos : 0 < ‖x‖ := hδ₁.trans hx_small
      let u : E := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      let s : ℝ := τ / ‖x‖
      have hs_pos : 0 < s := div_pos hτ hx_pos
      have hs_lt : s < τ₀ := by
        have hs1 : s ≤ τ / δ₁ := div_le_div_of_nonneg_left hτ.le hδ₁ hx_small.le
        have hs2 : τ ≤ τ₀ * δ₁ / 2 := min_le_left _ _
        have hs3 : τ / δ₁ ≤ τ₀ / 2 := (div_le_iff₀ hδ₁).mpr (by linarith)
        linarith
      have hmod_s := hmod s hs_pos hs_lt
      have hsm_u :=
        (NormedSpace.le_modulusOfSmoothness (E := E) (τ := s) hu_norm hv_norm).trans hmod_s
      have hxu_add : ‖x‖ • (u + s • v) = x + τ • v := by
        simp only [u, s, smul_add, smul_smul, mul_inv_cancel₀ hx_pos.ne',
          mul_div_cancel₀ _ hx_pos.ne', one_smul]
      have hxu_sub : ‖x‖ • (u - s • v) = x - τ • v := by
        simp only [u, s, smul_sub, smul_smul, mul_inv_cancel₀ hx_pos.ne',
          mul_div_cancel₀ _ hx_pos.ne', one_smul]
      have hsum_norm : ‖x + τ • v‖ + ‖x - τ • v‖ ≤ 2 * ‖x‖ + 2 * κ * τ := by
        have hna : ‖x + τ • v‖ = ‖x‖ * ‖u + s • v‖ := by
          rw [← hxu_add, norm_smul, Real.norm_of_nonneg hx_pos.le]
        have hnb : ‖x - τ • v‖ = ‖x‖ * ‖u - s • v‖ := by
          rw [← hxu_sub, norm_smul, Real.norm_of_nonneg hx_pos.le]
        rw [hna, hnb]
        have hsx : ‖x‖ * s = τ := mul_div_cancel₀ _ hx_pos.ne'
        nlinarith
      have hdiff_norm : |‖x + τ • v‖ - ‖x - τ • v‖| ≤ 2 * τ := by
        calc
          |‖x + τ • v‖ - ‖x - τ • v‖| ≤ ‖(x + τ • v) - (x - τ • v)‖ :=
            abs_norm_sub_norm_le _ _
          _ = ‖(2 * τ) • v‖ := by congr 1; module
          _ = 2 * τ * ‖v‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ ≤ 2 * τ := mul_le_of_le_one_right (by positivity) hv_norm
      have hsq_mid : (‖x + τ • v‖ ^ 2 + ‖x - τ • v‖ ^ 2) / 2 - ‖x‖ ^ 2 ≤ (η / 4) * τ := by
        have hsq_sum : 2 * (‖x + τ • v‖ ^ 2 + ‖x - τ • v‖ ^ 2) =
            (‖x + τ • v‖ + ‖x - τ • v‖) ^ 2 + (‖x + τ • v‖ - ‖x - τ • v‖) ^ 2 := by ring
        have hsq1 : (‖x + τ • v‖ + ‖x - τ • v‖) ^ 2 ≤ (2 * ‖x‖ + 2 * κ * τ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_norm 2
        have hsq2 : (‖x + τ • v‖ - ‖x - τ • v‖) ^ 2 ≤ (2 * τ) ^ 2 :=
          sq_le_sq.mpr (by simpa [abs_of_pos (by positivity : 0 < 2 * τ)] using hdiff_norm)
        have hkt_le1 : κ * τ ≤ 1 := by
          have hτ1 : τ ≤ 1 / (κ + 1) := (min_le_right _ _).trans (min_le_right _ _)
          have hm := mul_le_mul_of_nonneg_left hτ1 hκ.le
          have hdiv1 : κ * (1 / (κ + 1)) ≤ 1 := by
            rw [mul_one_div, div_le_one (by positivity)]; linarith
          linarith
        have hterm_a : 2 * ‖x‖ * κ * τ ≤ (η / 8) * τ := by
          have hk_mul : 2 * ‖x‖ * κ ≤ η / 8 := by
            dsimp [κ]
            calc
              2 * ‖x‖ * (η / (16 * (M + 1) ^ 2)) ≤
                  2 * (M + 1) * (η / (16 * (M + 1) ^ 2)) :=
                mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hη.le (by positivity))
              _ = η / (8 * (M + 1)) := by field_simp [(by positivity : M + 1 ≠ 0)]; ring
              _ ≤ η / 8 := div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
          exact mul_le_mul_of_nonneg_right hk_mul hτ.le
        have hterm_b : τ ^ 2 ≤ (η / 16) * τ := by
          have hτ2 : τ ≤ η / (16 * (M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
          have hτ3 : τ ≤ η / 16 := hτ2.trans
            (div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith))
          calc
            τ ^ 2 = τ * τ := sq τ
            _ ≤ (η / 16) * τ := mul_le_mul_of_nonneg_right hτ3 hτ.le
        have hexp1 : (2 * ‖x‖ + 2 * κ * τ) ^ 2 + (2 * τ) ^ 2 =
            4 * ‖x‖ ^ 2 + 4 * (2 * ‖x‖ * κ * τ) + 4 * ((κ * τ) * (κ * τ)) + 4 * τ ^ 2 := by
          ring
        have hkt_sq : (κ * τ) * (κ * τ) ≤ κ * τ := by
          calc
            (κ * τ) * (κ * τ) ≤ 1 * (κ * τ) :=
              mul_le_mul_of_nonneg_right hkt_le1 (mul_nonneg hκ.le hτ.le)
            _ = κ * τ := one_mul _
        have hk_bound : κ * τ ≤ (η / 16) * τ := by
          have hk_le : κ ≤ η / 16 := by
            dsimp [κ]
            have hM1 : 1 ≤ (M + 1) ^ 2 := by nlinarith
            exact div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
          exact mul_le_mul_of_nonneg_right hk_le hτ.le
        linarith only [hsq_sum, hsq1, hsq2, hterm_a, hterm_b, hexp1, hkt_sq, hk_bound]
      have hsq_pert : (‖y - τ • v‖ ^ 2 - ‖x - τ • v‖ ^ 2) / 2 + (‖x‖ ^ 2 - ‖y‖ ^ 2) / 2 ≤
          (η / 8) * τ := by
        have h1 : ‖y - τ • v‖ - ‖x - τ • v‖ ≤ ‖x - y‖ := by
          have ha := norm_sub_norm_le (y - τ • v) (x - τ • v)
          have heq : (y - τ • v) - (x - τ • v) = y - x := by abel
          rw [heq, norm_sub_rev y x] at ha
          exact ha
        have h2 : ‖y - τ • v‖ + ‖x - τ • v‖ ≤ 2 * M + 2 := by
          have ha : ‖y - τ • v‖ ≤ ‖y‖ + ‖τ • v‖ := norm_sub_le _ _
          have hb : ‖x - τ • v‖ ≤ ‖x‖ + ‖τ • v‖ := norm_sub_le _ _
          have hc : ‖τ • v‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg hτ.le]
            exact (mul_le_of_le_one_right hτ.le hv_norm).trans hτ_le1
          linarith only [ha, hb, hc, hx, hy]
        have h3 : ‖y - τ • v‖ ^ 2 - ‖x - τ • v‖ ^ 2 ≤ (2 * M + 2) * ‖x - y‖ := by
          rcases le_or_gt ‖x - τ • v‖ ‖y - τ • v‖ with hge | hlt
          · calc
              ‖y - τ • v‖ ^ 2 - ‖x - τ • v‖ ^ 2 =
                  (‖y - τ • v‖ + ‖x - τ • v‖) * (‖y - τ • v‖ - ‖x - τ • v‖) := by ring
              _ ≤ (2 * M + 2) * ‖x - y‖ :=
                mul_le_mul h2 h1 (sub_nonneg.mpr hge) (by positivity)
          · have hsq0 : ‖y - τ • v‖ ^ 2 ≤ ‖x - τ • v‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
            have hrhs0 : 0 ≤ (2 * M + 2) * ‖x - y‖ := by positivity
            linarith only [hsq0, hrhs0]
        have h4 : ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ 2 * M * ‖x - y‖ := by
          rcases le_or_gt ‖y‖ ‖x‖ with hge | hlt
          · have hd : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
            calc
              ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) := by ring
              _ ≤ (2 * M) * ‖x - y‖ :=
                mul_le_mul (by linarith only [hx, hy]) hd (sub_nonneg.mpr hge) (by positivity)
          · have hsq0 : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
            have hrhs0 : 0 ≤ 2 * M * ‖x - y‖ := by positivity
            linarith only [hsq0, hrhs0]
        have hδ_le : ‖x - y‖ ≤ (τ * η / 8) / (3 * M + 3) := hxy.le.trans (min_le_right _ _)
        have hmul_d : (3 * M + 3) * ‖x - y‖ ≤ τ * η / 8 :=
          (mul_le_mul_of_nonneg_left hδ_le (by positivity)).trans_eq
            (mul_div_cancel₀ _ (by positivity))
        have hnn_xy : 0 ≤ ‖x - y‖ := norm_nonneg _
        have hsum_coef : (2 * M + 2) * ‖x - y‖ + 2 * M * ‖x - y‖ ≤
            2 * ((3 * M + 3) * ‖x - y‖) := by
          have h1m : (2 * M + 2) + 2 * M ≤ 2 * (3 * M + 3) := by linarith only [hM]
          calc
            (2 * M + 2) * ‖x - y‖ + 2 * M * ‖x - y‖ =
                ((2 * M + 2) + 2 * M) * ‖x - y‖ := by ring
            _ ≤ (2 * (3 * M + 3)) * ‖x - y‖ := mul_le_mul_of_nonneg_right h1m hnn_xy
            _ = 2 * ((3 * M + 3) * ‖x - y‖) := by ring
        linarith only [h3, h4, hmul_d, hsum_coef]
      have htau_eval : τ * (NormedSpace.dualityMap ℝ x - NormedSpace.dualityMap ℝ y) v ≤
          (3 * η / 8) * τ := by
        rw [← sub_eq_add_neg] at h2
        simp only [sub_apply]
        linarith only [h1, h2, hsq_mid, hsq_pert]
      have heval_le : (NormedSpace.dualityMap ℝ x - NormedSpace.dualityMap ℝ y) v ≤ 3 * η / 8 :=
        le_of_mul_le_mul_right (by linarith only [htau_eval]) hτ
      linarith only [hv_ge, heval_le, hη]

private lemma isMaximalMonotoneOnSpace_smul_pos {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneOnSpace T)
    {c : ℝ} (hc : 0 < c) :
    IsMaximalMonotoneOnSpace (fun x : X ↦ (fun g : StrongDual ℝ X ↦ c • g) '' T x) := by
  rw [isMaximalMonotoneOnSpace_def, isMaximalMonotoneAlong_def,
    isMaximalMonotoneGraphAlong_def] at hT ⊢
  refine ⟨⟨fun {x₁ g₁} hg₁ {x₂ g₂} hg₂ ↦ ?_, fun {y f} hmax ↦ ?_⟩,
    fun y ↦ let ⟨u, hu⟩ := hT.2 y; ⟨c • u, u, hu, rfl⟩⟩
  · obtain ⟨u₁, hu₁, rfl⟩ := hg₁
    obtain ⟨u₂, hu₂, rfl⟩ := hg₂
    have hdiff : (c • u₁ - c • u₂) (x₁ - x₂) = c * (u₁ - u₂) (x₁ - x₂) := by
      simp only [sub_apply, smul_apply, smul_eq_mul]; ring
    simpa only [ContinuousLinearMap.id_apply, hdiff] using
      mul_nonneg hc.le (by simpa only [ContinuousLinearMap.id_apply] using hT.1.1 hu₁ hu₂)
  · refine ⟨c⁻¹ • f, hT.1.2 fun {x xstar} hxstar ↦ ?_, smul_inv_smul₀ hc.ne' f⟩
    have hm : 0 ≤ (c • xstar - f) (x - y) := by
      simpa only [ContinuousLinearMap.id_apply] using hmax ⟨xstar, hxstar, rfl⟩
    have hdiff : (c • xstar - f) (x - y) = c * (xstar - c⁻¹ • f) (x - y) := by
      simp only [sub_apply, smul_apply, smul_eq_mul]
      field_simp [hc.ne']
    rw [hdiff] at hm
    simpa only [ContinuousLinearMap.id_apply] using nonneg_of_mul_nonneg_right hm hc

end Helpers

/-! ### Surjectivity and maximal monotonicity of $T + \varepsilon J$ -/

section MaximalPerturbation

private lemma norm_combo_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (u₁ u₂ : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u₁ + b • u₂‖ ^ 2 ≤ a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 := by
  have htri : ‖a • u₁ + b • u₂‖ ≤ a * ‖u₁‖ + b * ‖u₂‖ := by
    calc
      ‖a • u₁ + b • u₂‖ ≤ ‖a • u₁‖ + ‖b • u₂‖ := norm_add_le _ _
      _ = a * ‖u₁‖ + b * ‖u₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • u₁ + b • u₂‖ ^ 2 ≤ (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 ≤ a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 := by
    have h1 : (a + b) * (a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2) - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 =
        a * b * (‖u₁‖ - ‖u₂‖) ^ 2 := by ring
    have h2 : 0 ≤ a * b * (‖u₁‖ - ‖u₂‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    rw [hab, one_mul] at h1
    linarith
  exact hsq.trans hdiff

/-- **Rockafellar's surjectivity theorem for duality-regularized operators**: if $X$ is a
reflexive, uniformly convex and uniformly smooth real Banach space, $T : X \to 2^{X^*}$ is
maximal monotone on $X$, and $\varepsilon > 0$, then $T^\varepsilon = T + \varepsilon J$ is
surjective onto $X^*$ (without requiring `IsBoundedMap T` or separability). -/
theorem surjective_perturbDuality_of_isMaximalMonotoneOnSpace {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
    [NormedSpace.IsUniformlySmooth X] {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneOnSpace T) {ε : ℝ} (hε : 0 < ε) (f₀ : StrongDual ℝ X) :
    ∃ u : X, f₀ ∈ perturbDuality (ContinuousLinearMap.id ℝ X) T ε u := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := X)
  rw [isMaximalMonotoneOnSpace_def, isMaximalMonotoneAlong_def,
    isMaximalMonotoneGraphAlong_def] at hT
  choose xstar_sel hxstar_sel using hT.2
  let R : ℝ := (2 / ε) * (‖xstar_sel 0 - f₀‖ + 1) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let K : Set (WeakSpace ℝ X) := toWeakSpace ℝ X '' Metric.closedBall (0 : X) R
  have hK_ne : K.Nonempty := ⟨toWeakSpace ℝ X 0, 0, Metric.mem_closedBall_self hR_pos.le, rfl⟩
  have hK_comp : IsCompact K := TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : X) R
  have hK_conv : Convex ℝ K :=
    (convex_closedBall (0 : X) R).linear_image (toWeakSpace ℝ X).toLinearMap
  let F_kkm : WeakSpace ℝ X → Set (WeakSpace ℝ X) := fun x ↦
    let w : X := (toWeakSpace ℝ X).symm x
    {y ∈ K | 0 ≤ (xstar_sel w - f₀) (w - (toWeakSpace ℝ X).symm y) +
      (ε / 2) * (‖w‖ ^ 2 - ‖(toWeakSpace ℝ X).symm y‖ ^ 2)}
  have hKKM : IsKKMMapOn K F_kkm := by
    rw [isKKMMapOn_iff]
    intro A hAK _ _ y hy
    have hyK : y ∈ K := convexHull_min hAK hK_conv hy
    by_contra hy_not
    let v : X := (toWeakSpace ℝ X).symm y
    let H : Set (WeakSpace ℝ X) :=
      {z : WeakSpace ℝ X | (xstar_sel v - f₀) ((toWeakSpace ℝ X).symm z - v) +
        (ε / 2) * (‖(toWeakSpace ℝ X).symm z‖ ^ 2 - ‖v‖ ^ 2) < 0}
    have hH_conv : Convex ℝ H := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change (xstar_sel v - f₀) ((toWeakSpace ℝ X).symm (a • z₁ + b • z₂) - v) +
        (ε / 2) * (‖(toWeakSpace ℝ X).symm (a • z₁ + b • z₂)‖ ^ 2 - ‖v‖ ^ 2) < 0
      have hz₁' : (xstar_sel v - f₀) ((toWeakSpace ℝ X).symm z₁ - v) +
          (ε / 2) * (‖(toWeakSpace ℝ X).symm z₁‖ ^ 2 - ‖v‖ ^ 2) < 0 := hz₁
      have hz₂' : (xstar_sel v - f₀) ((toWeakSpace ℝ X).symm z₂ - v) +
          (ε / 2) * (‖(toWeakSpace ℝ X).symm z₂‖ ^ 2 - ‖v‖ ^ 2) < 0 := hz₂
      have hlin : (xstar_sel v - f₀) ((toWeakSpace ℝ X).symm (a • z₁ + b • z₂) - v) =
          a * (xstar_sel v - f₀) ((toWeakSpace ℝ X).symm z₁ - v) +
          b * (xstar_sel v - f₀) ((toWeakSpace ℝ X).symm z₂ - v) := by
        have hvec : (toWeakSpace ℝ X).symm (a • z₁ + b • z₂) - v =
            a • ((toWeakSpace ℝ X).symm z₁ - v) + b • ((toWeakSpace ℝ X).symm z₂ - v) := by
          calc
            (toWeakSpace ℝ X).symm (a • z₁ + b • z₂) - v
              = a • (toWeakSpace ℝ X).symm z₁ + b • (toWeakSpace ℝ X).symm z₂ - (a + b) • v := by
                rw [map_add, map_smul, map_smul, hab, one_smul]
            _ = a • ((toWeakSpace ℝ X).symm z₁ - v) + b • ((toWeakSpace ℝ X).symm z₂ - v) := by
                rw [add_smul, smul_sub, smul_sub]; abel
        rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hsq : ‖(toWeakSpace ℝ X).symm (a • z₁ + b • z₂)‖ ^ 2 - ‖v‖ ^ 2 ≤
          a * (‖(toWeakSpace ℝ X).symm z₁‖ ^ 2 - ‖v‖ ^ 2) +
          b * (‖(toWeakSpace ℝ X).symm z₂‖ ^ 2 - ‖v‖ ^ 2) := by
        rw [map_add, map_smul, map_smul]
        have hc := norm_combo_sq_le ((toWeakSpace ℝ X).symm z₁) ((toWeakSpace ℝ X).symm z₂)
          ha hb hab
        have hv_id : a * ‖v‖ ^ 2 + b * ‖v‖ ^ 2 = ‖v‖ ^ 2 := by
          calc
            a * ‖v‖ ^ 2 + b * ‖v‖ ^ 2 = (a + b) * ‖v‖ ^ 2 := by ring
            _ = ‖v‖ ^ 2 := by rw [hab, one_mul]
        linarith
      have hmul_sq := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ ε / 2)
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; linarith
      · have hneg1 : a * ((xstar_sel v - f₀) ((toWeakSpace ℝ X).symm z₁ - v) +
            (ε / 2) * (‖(toWeakSpace ℝ X).symm z₁‖ ^ 2 - ‖v‖ ^ 2)) < 0 :=
          mul_neg_of_pos_of_neg ha_pos hz₁'
        have hnp2 : b * ((xstar_sel v - f₀) ((toWeakSpace ℝ X).symm z₂ - v) +
            (ε / 2) * (‖(toWeakSpace ℝ X).symm z₂‖ ^ 2 - ‖v‖ ^ 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hb hz₂'.le
        linarith
    have hAH : A ⊆ H := by
      intro x hxA
      have hyFx : y ∉ F_kkm x := fun hmem ↦ hy_not (Set.mem_biUnion hxA hmem)
      let w : X := (toWeakSpace ℝ X).symm x
      have hlt_x : (xstar_sel w - f₀) (w - v) + (ε / 2) * (‖w‖ ^ 2 - ‖v‖ ^ 2) < 0 := by
        dsimp only [F_kkm] at hyFx
        rw [Set.mem_sep_iff, not_and] at hyFx
        exact lt_of_not_ge (hyFx hyK)
      have hmono_x : 0 ≤ (xstar_sel w - xstar_sel v) (w - v) := by
        simpa only [ContinuousLinearMap.id_apply] using hT.1.1 (hxstar_sel w) (hxstar_sel v)
      have hdiff : (xstar_sel w - xstar_sel v) (w - v) =
          (xstar_sel w - f₀) (w - v) - (xstar_sel v - f₀) (w - v) := by
        simp only [sub_apply]; ring
      change (xstar_sel v - f₀) (w - v) + (ε / 2) * (‖w‖ ^ 2 - ‖v‖ ^ 2) < 0
      linarith
    have hyH : (xstar_sel v - f₀) (v - v) + (ε / 2) * (‖v‖ ^ 2 - ‖v‖ ^ 2) < 0 :=
      convexHull_min hAH hH_conv hy
    simp only [sub_self, map_zero, mul_zero, add_zero] at hyH
    exact lt_irrefl 0 hyH
  have hclosed : ∀ x ∈ K, IsClosed (((↑) : K → WeakSpace ℝ X) ⁻¹' F_kkm x) := by
    intro x _
    let w : X := (toWeakSpace ℝ X).symm x
    let φ : StrongDual ℝ X := xstar_sel w - f₀
    let Cw : ℝ := φ w + (ε / 2) * ‖w‖ ^ 2
    let Sw : Set X := {u : X | ‖u‖ ≤ R ∧ φ u + (ε / 2) * ‖u‖ ^ 2 ≤ Cw}
    have hSw_bdd : Bornology.IsBounded Sw :=
      Metric.isBounded_closedBall.subset fun u hu ↦ mem_closedBall_zero_iff.mpr hu.1
    have hSw_closed : IsClosed Sw :=
      (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le (φ.continuous.add (continuous_const.mul (continuous_norm.pow 2)))
          continuous_const)
    have hSw_conv : Convex ℝ Sw := by
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      refine ⟨?_, ?_⟩
      · calc
          ‖a • u₁ + b • u₂‖ ≤ ‖a • u₁‖ + ‖b • u₂‖ := norm_add_le _ _
          _ = a * ‖u₁‖ + b * ‖u₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * R + b * R :=
            add_le_add (mul_le_mul_of_nonneg_left hu₁.1 ha) (mul_le_mul_of_nonneg_left hu₂.1 hb)
          _ = R := by rw [← add_mul, hab, one_mul]
      · have hsq := mul_le_mul_of_nonneg_left (norm_combo_sq_le u₁ u₂ ha hb hab)
          (by positivity : 0 ≤ ε / 2)
        have hφ : φ (a • u₁ + b • u₂) = a * φ u₁ + b * φ u₂ := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have h1 := mul_le_mul_of_nonneg_left hu₁.2 ha
        have h2 := mul_le_mul_of_nonneg_left hu₂.2 hb
        have hCw : (a + b) * Cw = Cw := by rw [hab, one_mul]
        linarith
    have hSw_comp : IsCompact (toWeakSpace ℝ X '' Sw) := by
      rw [← hSw_closed.closure_eq, hSw_conv.toWeakSpace_closure ℝ]
      exact TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hSw_bdd
    have hF_eq : F_kkm x = toWeakSpace ℝ X '' Sw := by
      ext y
      constructor
      · rintro ⟨⟨u, hu_ball, rfl⟩, hineq⟩
        refine ⟨u, ⟨mem_closedBall_zero_iff.mp hu_ball, ?_⟩, rfl⟩
        simp only [LinearEquiv.symm_apply_apply] at hineq
        have hφ_sub : φ (w - u) = φ w - φ u := map_sub φ w u
        dsimp only [φ, Cw] at hφ_sub ⊢
        linarith
      · rintro ⟨u, ⟨huR, huCw⟩, rfl⟩
        refine ⟨⟨u, mem_closedBall_zero_iff.mpr huR, rfl⟩, ?_⟩
        simp only [LinearEquiv.symm_apply_apply]
        have hφ_sub : φ (w - u) = φ w - φ u := map_sub φ w u
        dsimp only [φ, Cw] at huCw hφ_sub ⊢
        linarith
    rw [hF_eq]
    exact hSw_comp.isClosed.preimage continuous_subtype_val
  obtain ⟨y₀, hy₀K, hy₀F⟩ :=
    hKKM.exists_mem_forall_mem_of_isCompact Set.Subset.rfl hK_ne hK_comp hK_conv hclosed
  obtain ⟨u₀, hu₀_ball, rfl⟩ := hy₀K
  have hu₀_le : ‖u₀‖ ≤ R := mem_closedBall_zero_iff.mp hu₀_ball
  have hvar : ∀ w : X, ‖w‖ ≤ R →
      0 ≤ (xstar_sel w - f₀) (w - u₀) + (ε / 2) * (‖w‖ ^ 2 - ‖u₀‖ ^ 2) := by
    intro w hw
    have hwK : toWeakSpace ℝ X w ∈ K := ⟨w, mem_closedBall_zero_iff.mpr hw, rfl⟩
    have hmem := (hy₀F (toWeakSpace ℝ X w) hwK).2
    simpa only [LinearEquiv.symm_apply_apply] using hmem
  have hu₀_lt : ‖u₀‖ < R := by
    have h0 := hvar 0 (by rw [norm_zero]; exact hR_pos.le)
    simp only [zero_sub, map_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0
    have h1 : -(xstar_sel 0 - f₀) u₀ ≤ ‖xstar_sel 0 - f₀‖ * ‖u₀‖ := by
      calc
        -(xstar_sel 0 - f₀) u₀ ≤ |(xstar_sel 0 - f₀) u₀| := neg_le_abs _
        _ ≤ ‖xstar_sel 0 - f₀‖ * ‖u₀‖ := by
          simpa only [Real.norm_eq_abs] using (xstar_sel 0 - f₀).le_opNorm u₀
    have hquad : (ε / 2) * ‖u₀‖ ^ 2 ≤ ‖xstar_sel 0 - f₀‖ * ‖u₀‖ := by linarith
    rcases eq_or_lt_of_le (norm_nonneg u₀) with hzero | hpos
    · linarith [hzero, hR_pos]
    · have hsq_eq : (ε / 2) * ‖u₀‖ * ‖u₀‖ = (ε / 2) * ‖u₀‖ ^ 2 := by ring
      have hmul_le : (ε / 2) * ‖u₀‖ * ‖u₀‖ ≤ ‖xstar_sel 0 - f₀‖ * ‖u₀‖ :=
        hsq_eq.trans_le hquad
      have hmul : (ε / 2) * ‖u₀‖ ≤ ‖xstar_sel 0 - f₀‖ :=
        le_of_mul_le_mul_right hmul_le hpos
      have hdiv : ‖u₀‖ ≤ (2 / ε) * ‖xstar_sel 0 - f₀‖ := by
        have hne : ε ≠ 0 := hε.ne'
        have hm2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / ε)
        have hid : (2 / ε) * ((ε / 2) * ‖u₀‖) = ‖u₀‖ := by field_simp [hne]
        exact hid ▸ hm2
      dsimp only [R]
      have hlt_add : (2 / ε) * ‖xstar_sel 0 - f₀‖ < (2 / ε) * (‖xstar_sel 0 - f₀‖ + 1) + 1 := by
        have hpos_div : 0 < 2 / ε := by positivity
        nlinarith
      exact hdiv.trans_lt hlt_add
  refine ⟨u₀, mem_perturbDuality_iff.mpr ?_⟩
  rw [ContinuousLinearMap.id_apply]
  refine hT.1.2 fun {z zstar} hzstar ↦ ?_
  let δ : ℝ := min 1 ((R - ‖u₀‖) / (‖z - u₀‖ + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (sub_pos.mpr hu₀_lt) (by positivity))
  have htend_J : Tendsto (fun t : ℝ ↦
      (zstar - f₀) (z - u₀) + ε * NormedSpace.dualityMap ℝ (u₀ + t • (z - u₀)) (z - u₀))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (𝓝 ((zstar - (f₀ - ε • NormedSpace.dualityMap ℝ u₀)) (z - u₀))) := by
    have hcont_w : Continuous (fun t : ℝ ↦ u₀ + t • (z - u₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hcont_J : Continuous (fun t : ℝ ↦
        NormedSpace.dualityMap ℝ (u₀ + t • (z - u₀)) (z - u₀)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (z - u₀)).continuous.comp continuous_dualityMap).comp hcont_w
    have hcont_tot : Continuous (fun t : ℝ ↦
        (zstar - f₀) (z - u₀) + ε * NormedSpace.dualityMap ℝ (u₀ + t • (z - u₀)) (z - u₀)) :=
      continuous_const.add (continuous_const.mul hcont_J)
    have h0_eq : (zstar - f₀) (z - u₀) +
        ε * NormedSpace.dualityMap ℝ (u₀ + (0 : ℝ) • (z - u₀)) (z - u₀) =
        (zstar - (f₀ - ε • NormedSpace.dualityMap ℝ u₀)) (z - u₀) := by
      simp only [zero_smul, add_zero, sub_apply, smul_apply, smul_eq_mul]; ring
    exact h0_eq ▸ hcont_tot.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      0 ≤ (zstar - f₀) (z - u₀) +
        ε * NormedSpace.dualityMap ℝ (u₀ + t • (z - u₀)) (z - u₀) := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
    let wt : X := u₀ + t • (z - u₀)
    have ht_lt1 : t < 1 := ht.2.trans_le (min_le_left _ _)
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
    have hwt_R : ‖wt‖ ≤ R := by
      have ht_div : t < (R - ‖u₀‖) / (‖z - u₀‖ + 1) := ht.2.trans_le (min_le_right _ _)
      have hmul1 : t * (‖z - u₀‖ + 1) < R - ‖u₀‖ := (lt_div_iff₀ (by positivity)).mp ht_div
      have hmul2 : t * ‖z - u₀‖ ≤ t * (‖z - u₀‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.1.le
      calc
        ‖wt‖ ≤ ‖u₀‖ + ‖t • (z - u₀)‖ := norm_add_le _ _
        _ = ‖u₀‖ + t * ‖z - u₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        _ ≤ R := by linarith
    have hkkm_t := hvar wt hwt_R
    have hwt_sub : wt - u₀ = t • (z - u₀) := add_sub_cancel_left u₀ _
    have hz_wt : z - wt = (1 - t) • (z - u₀) := by
      dsimp only [wt]; rw [sub_smul, one_smul]; abel
    have hmono_t : 0 ≤ (zstar - xstar_sel wt) (z - wt) := by
      simpa only [ContinuousLinearMap.id_apply] using hT.1.1 hzstar (hxstar_sel wt)
    rw [hz_wt, map_smul, smul_eq_mul] at hmono_t
    have hmono_dir : xstar_sel wt (z - u₀) ≤ zstar (z - u₀) := by
      have hnn := nonneg_of_mul_nonneg_right hmono_t h1t_pos
      simpa only [sub_apply, sub_nonneg] using hnn
    have hJ_subgrad : (1 / 2 : ℝ) * (‖wt‖ ^ 2 - ‖u₀‖ ^ 2) ≤
        NormedSpace.dualityMap ℝ wt (wt - u₀) := by
      rw [map_sub, NormedSpace.dualityMap_apply_self, RCLike.ofReal_real_eq_id, id_eq]
      have hJu : NormedSpace.dualityMap ℝ wt u₀ ≤ ‖wt‖ * ‖u₀‖ := by
        calc
          NormedSpace.dualityMap ℝ wt u₀ ≤ |NormedSpace.dualityMap ℝ wt u₀| := le_abs_self _
          _ ≤ ‖NormedSpace.dualityMap ℝ wt‖ * ‖u₀‖ := (NormedSpace.dualityMap ℝ wt).le_opNorm u₀
          _ = ‖wt‖ * ‖u₀‖ := by rw [NormedSpace.norm_dualityMap]
      nlinarith [sq_nonneg (‖wt‖ - ‖u₀‖)]
    have hmul_J : (ε / 2) * (‖wt‖ ^ 2 - ‖u₀‖ ^ 2) ≤
        t * (ε * NormedSpace.dualityMap ℝ wt (z - u₀)) := by
      have hm := mul_le_mul_of_nonneg_left hJ_subgrad hε.le
      rw [hwt_sub, map_smul, smul_eq_mul] at hm
      linarith [show ε * ((1 / 2 : ℝ) * (‖wt‖ ^ 2 - ‖u₀‖ ^ 2)) =
        (ε / 2) * (‖wt‖ ^ 2 - ‖u₀‖ ^ 2) by ring,
        show ε * (t * NormedSpace.dualityMap ℝ wt (z - u₀)) =
          t * (ε * NormedSpace.dualityMap ℝ wt (z - u₀)) by ring]
    have hmul_T : (xstar_sel wt - f₀) (wt - u₀) ≤ t * (zstar - f₀) (z - u₀) := by
      rw [hwt_sub, map_smul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ ht.1.le
      simp only [sub_apply]; linarith
    have ht_prod : 0 ≤ t * ((zstar - f₀) (z - u₀) +
        ε * NormedSpace.dualityMap ℝ wt (z - u₀)) := by
      linarith [hkkm_t, hmul_T, hmul_J]
    exact nonneg_of_mul_nonneg_right ht_prod ht.1
  simpa only [ContinuousLinearMap.id_apply] using ge_of_tendsto htend_J hev

/-- **Maximal monotonicity of duality-regularized operators**: if $X$ is a reflexive, uniformly
convex and uniformly smooth real Banach space, $T : X \to 2^{X^*}$ is maximal monotone on $X$,
and $\varepsilon > 0$, then $T^\varepsilon = T + \varepsilon J$ is maximal monotone on $X$
(without requiring `IsBoundedMap T` or separability). -/
theorem isMaximalMonotoneOnSpace_perturbDuality {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneOnSpace T) {ε : ℝ} (hε : 0 < ε) :
    IsMaximalMonotoneOnSpace (perturbDuality (ContinuousLinearMap.id ℝ X) T ε) := by
  have hT_keep := hT
  rw [isMaximalMonotoneOnSpace_def, isMaximalMonotoneAlong_def,
    isMaximalMonotoneGraphAlong_def] at hT ⊢
  refine ⟨⟨fun {x₁ g₁} hg₁ {x₂ g₂} hg₂ ↦ ?_, fun {y₀ f₀} hminty ↦ ?_⟩,
    fun y ↦ let ⟨u, hu⟩ := hT.2 y; ⟨u + ε • NormedSpace.dualityMap ℝ y,
      by simp [mem_perturbDuality_iff, hu]⟩⟩
  · rw [mem_perturbDuality_iff, ContinuousLinearMap.id_apply] at hg₁ hg₂
    have hm : 0 ≤ ((g₁ - ε • NormedSpace.dualityMap ℝ x₁) -
        (g₂ - ε • NormedSpace.dualityMap ℝ x₂)) (x₁ - x₂) := by
      simpa only [ContinuousLinearMap.id_apply] using hT.1.1 hg₁ hg₂
    have hJ : 0 ≤ (NormedSpace.dualityMap ℝ x₁ - NormedSpace.dualityMap ℝ x₂) (x₁ - x₂) := by
      rcases eq_or_ne x₁ x₂ with rfl | hne
      · simp
      · have hlt := NormedSpace.dualityMapP_strictMono (E := X) (by norm_num : (1 : ℝ) < 2) hne
        rw [NormedSpace.dualityMapP_two, NormedSpace.dualityMapP_two] at hlt
        exact hlt.le
    have hsplit : (g₁ - g₂) (x₁ - x₂) =
        ((g₁ - ε • NormedSpace.dualityMap ℝ x₁) - (g₂ - ε • NormedSpace.dualityMap ℝ x₂))
          (x₁ - x₂) +
        ε * (NormedSpace.dualityMap ℝ x₁ - NormedSpace.dualityMap ℝ x₂) (x₁ - x₂) := by
      simp only [sub_apply, smul_apply, smul_eq_mul]; ring
    simp only [ContinuousLinearMap.id_apply, hsplit]
    exact add_nonneg hm (mul_nonneg hε.le hJ)
  · obtain ⟨u, hu_mem⟩ := surjective_perturbDuality_of_isMaximalMonotoneOnSpace hT_keep hε f₀
    rw [mem_perturbDuality_iff, ContinuousLinearMap.id_apply] at hu_mem
    set xstar_u : StrongDual ℝ X := f₀ - ε • NormedSpace.dualityMap ℝ u
    have hxstar_u_mem : xstar_u ∈ T u := hu_mem
    have hu_eq_y₀ : u = y₀ := by
      by_contra hne
      let y_half : X := (1 / 2 : ℝ) • y₀ + (1 / 2 : ℝ) • u
      obtain ⟨xstar_h, hxstar_h⟩ := hT.2 y_half
      have hm1 : 0 ≤ (xstar_h + ε • NormedSpace.dualityMap ℝ y_half - f₀) (y_half - y₀) :=
        hminty (mem_perturbDuality_iff.mpr (by simpa [ContinuousLinearMap.id_apply] using hxstar_h))
      have hy1 : y_half - y₀ = (1 / 2 : ℝ) • (u - y₀) := by
        dsimp [y_half]; module
      rw [hy1, map_smul, smul_eq_mul] at hm1
      have hm1' : 0 ≤ (xstar_h + ε • NormedSpace.dualityMap ℝ y_half - f₀) (u - y₀) := by linarith
      have hm2 : 0 ≤ (xstar_u - xstar_h) (u - y_half) := by
        simpa only [ContinuousLinearMap.id_apply] using hT.1.1 hxstar_u_mem hxstar_h
      have hy2 : u - y_half = (1 / 2 : ℝ) • (u - y₀) := by
        dsimp [y_half]; module
      rw [hy2, map_smul, smul_eq_mul] at hm2
      have hm2' : 0 ≤ (xstar_u - xstar_h) (u - y₀) := by linarith
      have hsum_J : (xstar_h + ε • NormedSpace.dualityMap ℝ y_half - f₀) (u - y₀) +
          (xstar_u - xstar_h) (u - y₀) =
          ε * (NormedSpace.dualityMap ℝ y_half - NormedSpace.dualityMap ℝ u) (u - y₀) := by
        simp only [xstar_u, add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
      have hJ_nonneg : 0 ≤ (NormedSpace.dualityMap ℝ y_half - NormedSpace.dualityMap ℝ u)
          (u - y_half) := by
        rw [hy2, map_smul, smul_eq_mul]
        have hpos1 : 0 ≤ ε * (NormedSpace.dualityMap ℝ y_half - NormedSpace.dualityMap ℝ u)
            (u - y₀) := by linarith
        nlinarith
      have hne_yh : u ≠ y_half := by
        intro hEq
        apply hne
        have h0 : u - y_half = 0 := sub_eq_zero.mpr hEq
        rw [hy2, smul_eq_zero] at h0
        rcases h0 with h | h
        · norm_num at h
        · exact sub_eq_zero.mp h
      have hlt := NormedSpace.dualityMapP_strictMono (E := X) (by norm_num : (1 : ℝ) < 2) hne_yh
      rw [NormedSpace.dualityMapP_two, NormedSpace.dualityMapP_two] at hlt
      simp only [sub_apply] at hlt hJ_nonneg
      linarith
    rw [mem_perturbDuality_iff, ContinuousLinearMap.id_apply]
    have hxstar_0 : xstar_u = f₀ - ε • NormedSpace.dualityMap ℝ y₀ := by
      dsimp only [xstar_u]
      rw [hu_eq_y₀]
    rw [hu_eq_y₀, hxstar_0] at hxstar_u_mem
    exact hxstar_u_mem

end MaximalPerturbation

/-! ### Affine duality homotopy and De Figueiredo's Theorem (`main.tex`, lines 488–528) -/

section DeFigueiredo

/-- Kadec–Klee extraction from duality-map monotonicity gap: if `u k ⇀ u₀` weakly and
`(J(u k) - J(u₀))(u k - u₀) → 0`, then `u k → u₀` in norm. -/
theorem tendsto_norm_of_dualityMap_sub_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] [NormedSpace.IsSmoothNorm E]
    {u : ℕ → E} {u₀ : E}
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E u₀)))
    (hJ_lim : Tendsto (fun k ↦ (NormedSpace.dualityMap ℝ (u k) - NormedSpace.dualityMap ℝ u₀)
      (u k - u₀)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 u₀) := by
  have hsq (k : ℕ) : (‖u k‖ - ‖u₀‖) ^ 2 ≤
      (NormedSpace.dualityMap ℝ (u k) - NormedSpace.dualityMap ℝ u₀) (u k - u₀) := by
    have hexp : (NormedSpace.dualityMap ℝ (u k) - NormedSpace.dualityMap ℝ u₀) (u k - u₀) =
        ‖u k‖ ^ 2 + ‖u₀‖ ^ 2 - NormedSpace.dualityMap ℝ (u k) u₀ -
        NormedSpace.dualityMap ℝ u₀ (u k) := by
      simp only [sub_apply, map_sub, NormedSpace.dualityMap_apply_self,
        RCLike.ofReal_real_eq_id, id_eq]
      ring
    have h1 : NormedSpace.dualityMap ℝ (u k) u₀ ≤ ‖u k‖ * ‖u₀‖ := by
      calc
        NormedSpace.dualityMap ℝ (u k) u₀ ≤ ‖NormedSpace.dualityMap ℝ (u k) u₀‖ :=
          le_abs_self _
        _ ≤ ‖NormedSpace.dualityMap ℝ (u k)‖ * ‖u₀‖ :=
          (NormedSpace.dualityMap ℝ (u k)).le_opNorm u₀
        _ = ‖u k‖ * ‖u₀‖ := by rw [NormedSpace.norm_dualityMap]
    have h2 : NormedSpace.dualityMap ℝ u₀ (u k) ≤ ‖u₀‖ * ‖u k‖ := by
      calc
        NormedSpace.dualityMap ℝ u₀ (u k) ≤ ‖NormedSpace.dualityMap ℝ u₀ (u k)‖ :=
          le_abs_self _
        _ ≤ ‖NormedSpace.dualityMap ℝ u₀‖ * ‖u k‖ :=
          (NormedSpace.dualityMap ℝ u₀).le_opNorm (u k)
        _ = ‖u₀‖ * ‖u k‖ := by rw [NormedSpace.norm_dualityMap]
    rw [hexp]
    nlinarith
  have hsq_tend : Tendsto (fun k ↦ (‖u k‖ - ‖u₀‖) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ_lim
      (fun _ ↦ sq_nonneg _) hsq
  have habs_tend : Tendsto (fun k ↦ |‖u k‖ - ‖u₀‖|) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h
  have hnorm_tend : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 ‖u₀‖) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr habs_tend
  exact NormedSpace.tendsto_iff_tendsto_weak_and_tendsto_norm.mpr ⟨hu_weak, hnorm_tend⟩

/-- Affine homotopy $h(t, x) = (1 - t) T(x) + t \{J(x)\}$ between a set-valued operator
$T : X \to 2^{X^*}$ and the single-valued duality map $J : X \to X^*$. -/
def affineDualityHomotopy {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedSpace.IsSmoothNorm X] (T : X → Set (StrongDual ℝ X)) (t : ℝ) (x : X) :
    Set (StrongDual ℝ X) :=
  {g : StrongDual ℝ X |
    ∃ ustar ∈ T x, g = (1 - t) • ustar + t • NormedSpace.dualityMap ℝ x}

theorem affineDualityHomotopy_def {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedSpace.IsSmoothNorm X] (T : X → Set (StrongDual ℝ X)) (t : ℝ) (x : X) :
    affineDualityHomotopy T t x =
      {g : StrongDual ℝ X |
        ∃ ustar ∈ T x,
          g = (1 - t) • ustar + t • NormedSpace.dualityMap ℝ x} := by
  unfold affineDualityHomotopy; rfl

@[simp, grind =] theorem mem_affineDualityHomotopy_iff {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.IsSmoothNorm X] {T : X → Set (StrongDual ℝ X)} {t : ℝ} {x : X}
    {g : StrongDual ℝ X} :
    g ∈ affineDualityHomotopy T t x ↔
      ∃ ustar ∈ T x, g = (1 - t) • ustar + t • NormedSpace.dualityMap ℝ x := by
  unfold affineDualityHomotopy; exact Iff.rfl

@[simp] theorem affineDualityHomotopy_zero {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedSpace.IsSmoothNorm X] (T : X → Set (StrongDual ℝ X)) :
    affineDualityHomotopy T 0 = T := by
  ext x g; simp [affineDualityHomotopy]

theorem affineDualityHomotopy_one_of_nonempty {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.IsSmoothNorm X] {T : X → Set (StrongDual ℝ X)}
    (hne : ∀ x : X, (T x).Nonempty) :
    affineDualityHomotopy T 1 =
      fun x : X ↦ ({NormedSpace.dualityMap ℝ x} : Set (StrongDual ℝ X)) := by
  ext x g
  simp only [mem_affineDualityHomotopy_iff, sub_self, zero_smul, zero_add, one_smul,
    mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ let ⟨u, hu⟩ := hne x; ⟨u, hu, h⟩⟩

/-- Admissibility of `affineDualityHomotopy T` on any open bounded set $D \subseteq X$ whenever
$0 \notin \mathrm{cl}\, h([0, 1] \times \partial D)$ (without requiring `IsBoundedMap T` or
separability). -/
theorem isAdmissibleMonotoneHomotopy_affineDuality {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X] [NormedSpace.IsUniformlySmooth X]
    {T : X → Set (StrongDual ℝ X)}
    (hT : IsMaximalMonotoneOnSpace T) {D : Set X}
    (hgap : (0 : StrongDual ℝ X) ∉
      closure (setImage (fun p : Set.Icc (0 : ℝ) 1 × X ↦ affineDualityHomotopy T p.1.1 p.2)
        (Set.univ ×ˢ frontier D))) :
    IsAdmissibleMonotoneHomotopy (ContinuousLinearMap.id ℝ X) (affineDualityHomotopy T) D := by
  have hne : ∀ x : X, (T x).Nonempty := (isMaximalMonotoneOnSpace_iff.mp hT).2
  have hT_loc : IsLocallyBoundedMap T := isLocallyBoundedMap_of_isMaximalMonotoneOnSpace hT
  rw [isAdmissibleMonotoneHomotopy_def]
  refine ⟨?_, ?_, ?_, ?_, hgap⟩
  · intro t ht
    by_cases ht0 : t = 0
    · rw [ht0, affineDualityHomotopy_zero, ← isMaximalMonotoneOnSpace_def]; exact hT
    · by_cases ht1 : t = 1
      · rw [ht1, affineDualityHomotopy_one_of_nonempty hne, ← isMaximalMonotoneOnSpace_def]
        exact isMaximalMonotoneOnSpace_dualityMap
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
        let lam : ℝ := t / (1 - t)
        have hlam_pos : 0 < lam := div_pos ht_pos h1t_pos
        have hpert_max : IsMaximalMonotoneOnSpace
            (perturbDuality (ContinuousLinearMap.id ℝ X) T lam) :=
          isMaximalMonotoneOnSpace_perturbDuality hT hlam_pos
        have hsmul_max := isMaximalMonotoneOnSpace_smul_pos hpert_max h1t_pos
        have heq : affineDualityHomotopy T t =
            fun x : X ↦ (fun g : StrongDual ℝ X ↦ (1 - t) • g) ''
              perturbDuality (ContinuousLinearMap.id ℝ X) T lam x := by
          ext x g
          simp only [mem_affineDualityHomotopy_iff, Set.mem_image, mem_perturbDuality_iff,
            ContinuousLinearMap.id_apply]
          constructor
          · rintro ⟨ustar, hustar, rfl⟩
            refine ⟨ustar + lam • NormedSpace.dualityMap ℝ x,
              by simpa only [add_sub_cancel_right] using hustar, ?_⟩
            rw [smul_add, smul_smul]
            have hmul : (1 - t) * lam = t := mul_div_cancel₀ t h1t_pos.ne'
            rw [hmul]
          · rintro ⟨u, hu, rfl⟩
            refine ⟨u - lam • NormedSpace.dualityMap ℝ x, hu, ?_⟩
            rw [smul_sub, smul_smul]
            have hmul : (1 - t) * lam = t := mul_div_cancel₀ t h1t_pos.ne'
            rw [hmul, sub_add_cancel]
        rw [heq, ← isMaximalMonotoneOnSpace_def]
        exact hsmul_max
  · rw [isLocallyBoundedMap_iff]
    intro p₀
    obtain ⟨U, hU, hUbdd⟩ := isLocallyBoundedMap_iff.mp hT_loc p₀.2
    obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hUbdd
    let C := max C₀ 0
    have hC0 : 0 ≤ C := le_max_right C₀ 0
    let V : Set X := U ∩ Metric.ball p₀.2 1
    have hV_nhds : V ∈ 𝓝 p₀.2 := Filter.inter_mem hU (Metric.ball_mem_nhds p₀.2 zero_lt_one)
    refine ⟨Set.univ ×ˢ V, ?_,
      isBounded_iff_forall_norm_le.mpr ⟨C + (‖p₀.2‖ + 1), fun g hg ↦ ?_⟩⟩
    · rw [nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem hV_nhds
    · obtain ⟨p, ⟨_, hpU, hpB⟩, ustar, hustar, rfl⟩ := mem_setImage_iff.mp hg
      have hp_norm : ‖p.2‖ ≤ ‖p₀.2‖ + 1 := by
        have hd : ‖p.2 - p₀.2‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hpB
        calc
          ‖p.2‖ ≤ ‖p.2 - p₀.2‖ + ‖p₀.2‖ := by simpa using norm_add_le (p.2 - p₀.2) p₀.2
          _ ≤ ‖p₀.2‖ + 1 := by linarith
      have hustar_norm : ‖ustar‖ ≤ C :=
        (hC₀ ustar (mem_setImage_iff.mpr ⟨p.2, hpU, hustar⟩)).trans (le_max_left C₀ 0)
      have h1t_nn : 0 ≤ 1 - p.1.1 := sub_nonneg.mpr p.1.2.2
      have ht_nn : 0 ≤ p.1.1 := p.1.2.1
      calc
        ‖(1 - p.1.1) • ustar + p.1.1 • NormedSpace.dualityMap ℝ p.2‖ ≤
            ‖(1 - p.1.1) • ustar‖ + ‖p.1.1 • NormedSpace.dualityMap ℝ p.2‖ := norm_add_le _ _
        _ = (1 - p.1.1) * ‖ustar‖ + p.1.1 * ‖p.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t_nn, Real.norm_of_nonneg ht_nn,
            NormedSpace.norm_dualityMap]
        _ ≤ (1 - p.1.1) * C + p.1.1 * (‖p₀.2‖ + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hustar_norm h1t_nn)
            (mul_le_mul_of_nonneg_left hp_norm ht_nn)
        _ ≤ 1 * C + 1 * (‖p₀.2‖ + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ ht_nn) hC0)
            (mul_le_mul_of_nonneg_right p.1.2.2 (by positivity))
        _ = C + (‖p₀.2‖ + 1) := by ring
  · intro t t₀ ht ht_tend y y₀ hy_tend xstar hxstar f hf_weak
    choose ustar hustar hxstar_eq using fun m ↦ mem_affineDualityHomotopy_iff.mp (hxstar m)
    have hgraph_closed : ∀ (u_seq : ℕ → X) (u₀ : X) (g_seq : ℕ → StrongDual ℝ X)
        (g₀ : StrongDual ℝ X),
        Tendsto u_seq atTop (𝓝 u₀) → (∀ m, g_seq m ∈ T (u_seq m)) →
        Tendsto (fun m ↦ StrongDual.toWeakDual (g_seq m)) atTop (𝓝 (StrongDual.toWeakDual g₀)) →
        g₀ ∈ T u₀ := by
      intro u_seq u₀ g_seq g₀ hu_lim hg_mem hg_wstar
      have hT_along : IsMaximalMonotoneAlong (ContinuousLinearMap.id ℝ X) T :=
        isMaximalMonotoneOnSpace_def T ▸ hT
      exact mem_of_tendsto_norm_of_tendsto_weakDual hT_along hu_lim hg_mem hg_wstar
    have hf_topDual : Tendsto (fun m ↦ StrongDual.toWeakDual (xstar m)) atTop
        (𝓝 (StrongDual.toWeakDual f)) :=
      tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun x ↦
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hf_weak
          (NormedSpace.inclusionInDoubleDual ℝ X x)
    have hJ_norm_tend : Tendsto (fun m ↦ NormedSpace.dualityMap ℝ (y m)) atTop
        (𝓝 (NormedSpace.dualityMap ℝ y₀)) :=
      (continuous_dualityMap.tendsto y₀).comp hy_tend
    have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto ht_tend (Eventually.of_forall ht)
    by_cases ht₀1 : t₀ = 1
    · rw [ht₀1, affineDualityHomotopy_one_of_nonempty hne, mem_singleton_iff]
      have hdiff_tend : Tendsto (fun m ↦ StrongDual.toWeakDual (xstar m -
          NormedSpace.dualityMap ℝ (y m))) atTop (𝓝 (StrongDual.toWeakDual (f -
          NormedSpace.dualityMap ℝ y₀))) := by
        refine tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun x ↦ ?_
        have h1 : Tendsto (fun m ↦ xstar m x) atTop (𝓝 (f x)) :=
          (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hf_topDual) x
        have h2 : Tendsto (fun m ↦ NormedSpace.dualityMap ℝ (y m) x) atTop
            (𝓝 (NormedSpace.dualityMap ℝ y₀ x)) :=
          ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto
            (NormedSpace.dualityMap ℝ y₀)).comp hJ_norm_tend
        change Tendsto (fun m ↦ (xstar m - NormedSpace.dualityMap ℝ (y m)) x) atTop
          (𝓝 ((f - NormedSpace.dualityMap ℝ y₀) x))
        simpa only [sub_apply] using h1.sub h2
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hy_tend) 1 zero_lt_one
      let M := max ((Finset.range (N + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun m ↦ ‖y m‖)) (‖y₀‖ + 1)
      have hy_bdd : ∀ m, ‖y m‖ ≤ M := by
        intro m
        by_cases hm : m ≤ N
        · exact (Finset.le_sup' (fun j ↦ ‖y j‖)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_left _ _)
        · have h1 := hN m (by omega); rw [dist_eq_norm] at h1
          calc
            ‖y m‖ ≤ ‖y m - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (y m - y₀) y₀
            _ ≤ 1 + ‖y₀‖ := add_le_add h1.le le_rfl
            _ ≤ M := (by linarith : 1 + ‖y₀‖ ≤ ‖y₀‖ + 1).trans (le_max_right _ _)
      obtain ⟨Cu, _, hustar_bdd⟩ :=
        exists_forall_norm_le_of_isLocallyBoundedMap_tendsto hT_loc hy_tend hustar
      have hnorm_zero : Tendsto (fun m ↦ xstar m - NormedSpace.dualityMap ℝ (y m)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1t : Tendsto (fun m ↦ (1 - t m) * (Cu + M)) atTop (𝓝 0) := by
          have hs : Tendsto (fun m ↦ 1 - t m) atTop (𝓝 0) := by
            simpa [ht₀1] using
              (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub ht_tend
          simpa using hs.mul
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Cu + M) atTop (𝓝 (Cu + M)))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1t
          (fun _ ↦ norm_nonneg _) fun m ↦ ?_
        have hsub_eq : xstar m - NormedSpace.dualityMap ℝ (y m) =
            (1 - t m) • (ustar m - NormedSpace.dualityMap ℝ (y m)) := by
          rw [hxstar_eq m]
          ext v
          simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
          ring
        rw [hsub_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ht m).2)]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (ht m).2)
        calc
          ‖ustar m - NormedSpace.dualityMap ℝ (y m)‖ ≤
              ‖ustar m‖ + ‖NormedSpace.dualityMap ℝ (y m)‖ := norm_sub_le _ _
          _ = ‖ustar m‖ + ‖y m‖ := by rw [NormedSpace.norm_dualityMap]
          _ ≤ Cu + M := add_le_add (hustar_bdd m) (hy_bdd m)
      have hweak_zero : Tendsto (fun m ↦ StrongDual.toWeakDual (xstar m -
          NormedSpace.dualityMap ℝ (y m))) atTop (𝓝 (StrongDual.toWeakDual 0)) := by
        refine tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun x ↦ ?_
        have h0 : Tendsto (fun m ↦ (xstar m - NormedSpace.dualityMap ℝ (y m)) x) atTop
            (𝓝 ((0 : StrongDual ℝ X) x)) :=
          ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto 0).comp hnorm_zero
        exact h0
      have heq_wd : StrongDual.toWeakDual (f - NormedSpace.dualityMap ℝ y₀) =
          StrongDual.toWeakDual (0 : StrongDual ℝ X) :=
        tendsto_nhds_unique hdiff_tend hweak_zero
      exact sub_eq_zero.mp (StrongDual.toWeakDual.injective heq_wd)
    · have h1t₀_pos : 0 < 1 - t₀ := sub_pos.mpr (lt_of_le_of_ne ht₀.2 ht₀1)
      have h1t_lim : Tendsto (fun m ↦ 1 - t m) atTop (𝓝 (1 - t₀)) :=
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub ht_tend
      have hev_pos : ∀ᶠ m in atTop, 0 < 1 - t m :=
        h1t_lim.eventually (Ioi_mem_nhds h1t₀_pos)
      have hustar_wstar : Tendsto (fun m ↦ StrongDual.toWeakDual (ustar m)) atTop
          (𝓝 (StrongDual.toWeakDual ((1 - t₀)⁻¹ • (f - t₀ • NormedSpace.dualityMap ℝ y₀)))) := by
        refine tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun x ↦ ?_
        have hfx : Tendsto (fun m ↦ xstar m x) atTop (𝓝 (f x)) :=
          (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hf_topDual) x
        have hJx : Tendsto (fun m ↦ NormedSpace.dualityMap ℝ (y m) x) atTop
            (𝓝 (NormedSpace.dualityMap ℝ y₀ x)) :=
          ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto
            (NormedSpace.dualityMap ℝ y₀)).comp hJ_norm_tend
        have hnum : Tendsto (fun m ↦ (xstar m - t m • NormedSpace.dualityMap ℝ (y m)) x) atTop
            (𝓝 ((f - t₀ • NormedSpace.dualityMap ℝ y₀) x)) := by
          simpa only [sub_apply, smul_apply, smul_eq_mul] using hfx.sub (ht_tend.mul hJx)
        have hdiv : Tendsto (fun m ↦ (1 - t m)⁻¹ *
              (xstar m - t m • NormedSpace.dualityMap ℝ (y m)) x) atTop
            (𝓝 ((1 - t₀)⁻¹ * (f - t₀ • NormedSpace.dualityMap ℝ y₀) x)) :=
          (h1t_lim.inv₀ h1t₀_pos.ne').mul hnum
        have hdiv' : Tendsto (fun m ↦ (1 - t m)⁻¹ *
              (xstar m - t m • NormedSpace.dualityMap ℝ (y m)) x) atTop
            (𝓝 (((1 - t₀)⁻¹ • (f - t₀ • NormedSpace.dualityMap ℝ y₀)) x)) := by
          simpa only [smul_apply, smul_eq_mul] using hdiv
        refine Tendsto.congr' ?_ hdiv'
        filter_upwards [hev_pos] with m hm
        have heq_u : (1 - t m)⁻¹ * (xstar m - t m • NormedSpace.dualityMap ℝ (y m)) x =
            ustar m x := by
          rw [hxstar_eq m]
          simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
          field_simp [hm.ne']
          ring
        change (1 - t m)⁻¹ * (xstar m - t m • NormedSpace.dualityMap ℝ (y m)) x = ustar m x
        exact heq_u
      have hu₀_mem := hgraph_closed y y₀ ustar
        ((1 - t₀)⁻¹ • (f - t₀ • NormedSpace.dualityMap ℝ y₀)) hy_tend hustar hustar_wstar
      refine mem_affineDualityHomotopy_iff.mpr
        ⟨(1 - t₀)⁻¹ • (f - t₀ • NormedSpace.dualityMap ℝ y₀), hu₀_mem, ?_⟩
      rw [smul_inv_smul₀ h1t₀_pos.ne', sub_add_cancel]
  · intro s₀ hs₀ z₀ zstar₀ hzstar₀ r hr hr_tend
    obtain ⟨ustar₀, hustar₀, rfl⟩ := mem_affineDualityHomotopy_iff.mp hzstar₀
    refine ⟨fun k ↦ (1 - r k) • ustar₀ + r k • NormedSpace.dualityMap ℝ z₀,
      fun k ↦ mem_affineDualityHomotopy_iff.mpr ⟨ustar₀, hustar₀, rfl⟩, ?_⟩
    have h1r : Tendsto (fun k ↦ 1 - r k) atTop (𝓝 (1 - s₀)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub hr_tend
    exact (h1r.smul tendsto_const_nhds).add (hr_tend.smul tendsto_const_nhds)

end DeFigueiredo

end Papers.arxiv_1805_07335
