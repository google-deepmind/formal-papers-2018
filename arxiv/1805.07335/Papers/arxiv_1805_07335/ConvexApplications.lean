module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat,
   "A new construction of the degree of maximal monotone maps", arXiv:1805.07335 (v2),
   https://arxiv.org/abs/1805.07335. Dedicated to the public domain (2018) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_1805_07335.DeFigueiredo
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.NormedSpace.DualityMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convex-Analytic Applications of Maximal Monotone Degree Theory

Section 3 of Mohammad Niksirat (`arXiv:1805.07335v2`, lines 532–653):

1. **Convex indicator of the closed ball and its subdifferential** (`indicatorClosedBall`,
   `subdiffIndicatorClosedBall`, `subdiffIndicatorClosedBall_of_mem_ball`,
   `subdiffIndicatorClosedBall_of_mem_sphere`,
   `isMaximalMonotoneGraphOnSpace_subdiffIndicatorClosedBall`; `main.tex` Equation (3.1),
   lines 536–550).
2. **De Figueiredo's surjectivity proposition for pseudomonotone perturbations of normal cones**
   (`IsPseudomonotoneMap`, `surjective_subdiffIndicatorClosedBall_add`; `main.tex` Proposition 3.2,
   lines 532–615).
3. **Browder's surjectivity theorem for demicontinuous monotone operators with locally bounded
   inverse** (`IsDemicontinuous`, `isMaximalMonotoneOnSpace_of_isDemicontinuous_monotone`,
   `surjective_of_demicontinuous_monotone_locallyBoundedPreimage`; `main.tex` Theorem 3.3,
   lines 620–653).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.07335v2`), Section 3:
- Proposition 3.2 (De Figueiredo, lines 532–615) and Equation (3.1) (lines 545–550)
- Theorem 3.3 (Browder, lines 620–653) and Equation (3.6) (lines 637–639)
-/

public section

open Bornology Filter Function Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1805_07335

universe u

/-! ### Indicator function of $\overline{B}_r(0)$ and its subdifferential -/

section IndicatorBall

/-- Extended-real convex indicator function of the closed ball $\overline{B}_r(0) \subseteq X$,
taking value $0$ on $\overline{B}_r(0)$ and $+\infty$ outside $\overline{B}_r(0)$ (`main.tex`
lines 536–539, corrected from the typo $1$ on $S_r$). -/
noncomputable def indicatorClosedBall {X : Type u} [NormedAddCommGroup X] (r : ℝ) (x : X) : EReal :=
  by classical exact if x ∈ Metric.closedBall (0 : X) r then (0 : EReal) else ⊤

@[simp, grind =] theorem indicatorClosedBall_of_mem_closedBall {X : Type u} [NormedAddCommGroup X]
    {r : ℝ} {x : X} (hx : x ∈ Metric.closedBall (0 : X) r) :
    indicatorClosedBall r x = 0 := by
  classical
  simp [indicatorClosedBall, hx]

@[simp, grind =] theorem indicatorClosedBall_of_notMem_closedBall {X : Type u}
    [NormedAddCommGroup X] {r : ℝ} {x : X} (hx : x ∉ Metric.closedBall (0 : X) r) :
    indicatorClosedBall r x = ⊤ := by
  classical
  simp [indicatorClosedBall, hx]

/-- Subdifferential $\partial I_{\overline{B}_r(0)} : X \to 2^{X^*}$ of the convex indicator of
$\overline{B}_r(0)$. -/
noncomputable def subdiffIndicatorClosedBall {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (r : ℝ) (x : X) : Set (StrongDual ℝ X) :=
  TauCeti.subdifferential (topDualPairing ℝ X).flip (indicatorClosedBall r) x

/-- Characterization of membership in $\partial I_{\overline{B}_r(0)}(x)$: $x \in \overline{B}_r(0)$
and $\langle y, x' - x \rangle \le 0$ for all $x' \in \overline{B}_r(0)$. -/
theorem mem_subdiffIndicatorClosedBall_iff {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℝ} {x : X} {y : StrongDual ℝ X} :
    y ∈ subdiffIndicatorClosedBall r x ↔
      x ∈ Metric.closedBall (0 : X) r ∧ ∀ x' ∈ Metric.closedBall (0 : X) r, y (x' - x) ≤ 0 := by
  classical
  by_cases hx : x ∈ Metric.closedBall (0 : X) r
  · have hfn : indicatorClosedBall r =
        fun z : X ↦ if z ∈ Metric.closedBall (0 : X) r then ((0 : ℝ) : EReal) else ⊤ := by
      ext z; simp [indicatorClosedBall]
    rw [subdiffIndicatorClosedBall, hfn,
      TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ X).flip hx]
    simp only [hx, true_and, zero_add, LinearMap.flip_apply, topDualPairing_apply]
  · simp [subdiffIndicatorClosedBall, hx,
      TauCeti.subdifferential_eq_empty_of_eq_top (topDualPairing ℝ X).flip
        (indicatorClosedBall_of_notMem_closedBall hx)]

/-- Outside $\overline{B}_r(0)$, $\partial I_{\overline{B}_r(0)}(x) = \emptyset$. -/
@[simp] theorem subdiffIndicatorClosedBall_of_notMem_closedBall {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℝ} {x : X}
    (hx : x ∉ Metric.closedBall (0 : X) r) :
    subdiffIndicatorClosedBall r x = ∅ := by
  ext y; simp [mem_subdiffIndicatorClosedBall_iff, hx]

/-- On the open ball $B_r(0)$, $\partial I_{\overline{B}_r(0)}(x) = \{0\}$ (`main.tex`
Equation (3.1), line 547). -/
theorem subdiffIndicatorClosedBall_of_mem_ball {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {r : ℝ} {x : X} (hx : x ∈ Metric.ball (0 : X) r) :
    subdiffIndicatorClosedBall r x = {0} := by
  ext y
  rw [mem_subdiffIndicatorClosedBall_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun hy ↦ ⟨Metric.ball_subset_closedBall hx, fun x' _ ↦ by
    simp [hy]⟩⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx
  ext v
  simp only [zero_apply]
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := (δ / 2) / ‖v‖
    have ht_pos : 0 < t := div_pos (half_pos hδ_pos) hvn
    have hmem_plus : x + t • v ∈ Metric.closedBall (0 : X) r :=
      Metric.ball_subset_closedBall <| hδ_sub <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        have hmul : t * ‖v‖ = δ / 2 := div_mul_cancel₀ _ hvn.ne'
        rw [hmul]
        exact half_lt_self hδ_pos
    have hmem_minus : x + (-t) • v ∈ Metric.closedBall (0 : X) r :=
      Metric.ball_subset_closedBall <| hδ_sub <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonpos (neg_nonpos.mpr ht_pos.le), neg_neg]
        have hmul : t * ‖v‖ = δ / 2 := div_mul_cancel₀ _ hvn.ne'
        rw [hmul]
        exact half_lt_self hδ_pos
    have h1 := hall (x + t • v) hmem_plus
    have h2 := hall (x + (-t) • v) hmem_minus
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h1 h2
    have hy_le : y v ≤ 0 := nonpos_of_mul_nonpos_right h1 ht_pos
    have hy_ge : 0 ≤ y v := by
      have hneg : -(t * y v) ≤ 0 := by linarith
      exact nonneg_of_mul_nonneg_right (by linarith) ht_pos
    exact le_antisymm hy_le hy_ge

/-- On the sphere $S_r(0)$ ($r > 0$) of a Gâteaux-smooth real normed space,
$\partial I_{\overline{B}_r(0)}(x) = \{\lambda J(x) \mid \lambda \ge 0\}$ (`main.tex`
Equation (3.1), line 548). -/
theorem subdiffIndicatorClosedBall_of_mem_sphere {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.IsSmoothNorm X] {r : ℝ} (hr : 0 < r) {x : X}
    (hx : x ∈ Metric.sphere (0 : X) r) :
    subdiffIndicatorClosedBall r x =
      {g : StrongDual ℝ X | ∃ lam : ℝ, 0 ≤ lam ∧ g = lam • NormedSpace.dualityMap ℝ x} := by
  have hnx : ‖x‖ = r := by simpa [mem_sphere_zero_iff_norm] using hx
  ext y
  rw [mem_subdiffIndicatorClosedBall_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun ⟨lam, hlam, hy_eq⟩ ↦
    ⟨Metric.sphere_subset_closedBall hx, fun x' hx' ↦ ?_⟩⟩
  · have hy0 : 0 ≤ y x := by
      have h0 := hall 0 (Metric.mem_closedBall.mpr (by simp [hr.le]))
      simpa using h0
    have hle_div : ‖y‖ ≤ y x / r := by
      refine ContinuousLinearMap.opNorm_le_bound y (div_nonneg hy0 hr.le) fun v ↦ ?_
      by_cases hv : v = 0
      · simp [hv]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let s : ℝ := r / ‖v‖
        have hs_pos : 0 < s := div_pos hr hvn
        have hpos_mem : s • v ∈ Metric.closedBall (0 : X) r := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg hs_pos.le]
          exact (div_mul_cancel₀ r hvn.ne').le
        have hneg_mem : (-s) • v ∈ Metric.closedBall (0 : X) r := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonpos (neg_nonpos.mpr hs_pos.le), neg_neg]
          exact (div_mul_cancel₀ r hvn.ne').le
        have h1 := hall (s • v) hpos_mem
        have h2 := hall ((-s) • v) hneg_mem
        rw [map_sub, map_smul, smul_eq_mul, sub_nonpos] at h1 h2
        have habs_s : s * |y v| ≤ y x := by
          rcases le_or_gt 0 (y v) with hyv | hyv
          · rwa [abs_of_nonneg hyv]
          · rw [abs_of_neg hyv]; linarith
        have hmul_v := mul_le_mul_of_nonneg_right habs_s (div_nonneg hvn.le hr.le)
        have hlhs : (s * |y v|) * (‖v‖ / r) = |y v| := by
          dsimp [s]
          field_simp [hvn.ne', hr.ne']
        have hrhs : y x * (‖v‖ / r) = (y x / r) * ‖v‖ := by ring
        rw [hlhs, hrhs] at hmul_v
        simpa [Real.norm_eq_abs] using hmul_v
    have hy_low : ‖y‖ * r ≤ y x := (le_div_iff₀ hr).mp hle_div
    have hy_up : y x ≤ ‖y‖ * r := by
      calc
        y x ≤ |y x| := le_abs_self _
        _ ≤ ‖y‖ * ‖x‖ := y.le_opNorm x
        _ = ‖y‖ * r := by rw [hnx]
    have hyx_eq : y x = ‖y‖ * r := le_antisymm hy_up hy_low
    by_cases hyn : ‖y‖ = 0
    · exact ⟨0, le_rfl, by simp [norm_eq_zero.mp hyn]⟩
    · have hyn_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hyn)
      let lam : ℝ := ‖y‖ / r
      have hlam_pos : 0 < lam := div_pos hyn_pos hr
      let zstar : StrongDual ℝ X := lam⁻¹ • y
      have hz_mem : zstar ∈ NormedSpace.dualitySetP (2 : ℝ) x := by
        rw [NormedSpace.mem_dualitySetP_iff_of_one_lt (by norm_num : (1 : ℝ) < 2)]
        have hzn : ‖zstar‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
          dsimp [lam]
          field_simp [hr.ne', hyn_pos.ne']
        refine ⟨?_, ?_⟩
        · simp only [zstar, smul_apply, smul_eq_mul, hyx_eq, hnx]
          dsimp [lam]
          field_simp [hr.ne', hyn_pos.ne']
          norm_cast
        · rw [hzn, hnx]; norm_num
      have hz_eq : zstar = NormedSpace.dualityMap ℝ x := by
        rw [← NormedSpace.dualityMapP_two]
        exact NormedSpace.eq_dualityMapP_of_mem_dualitySetP (by norm_num : (1 : ℝ) < 2) hz_mem
      refine ⟨lam, hlam_pos.le, ?_⟩
      rw [← hz_eq]
      simp [zstar, smul_smul, mul_inv_cancel₀ hlam_pos.ne']
  · rw [hy_eq, map_sub, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      NormedSpace.dualityMap_apply_self, hnx, RCLike.ofReal_real_eq_id, id_eq]
    have hx'n : ‖x'‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx'
    have hJx' : NormedSpace.dualityMap ℝ x x' ≤ r ^ 2 := by
      calc
        NormedSpace.dualityMap ℝ x x' ≤ |NormedSpace.dualityMap ℝ x x'| := le_abs_self _
        _ ≤ ‖NormedSpace.dualityMap ℝ x‖ * ‖x'‖ := (NormedSpace.dualityMap ℝ x).le_opNorm x'
        _ = ‖x‖ * ‖x'‖ := by rw [NormedSpace.norm_dualityMap]
        _ = r * ‖x'‖ := by rw [hnx]
        _ ≤ r * r := mul_le_mul_of_nonneg_left hx'n hr.le
        _ = r ^ 2 := (sq r).symm
    have hmul := mul_le_mul_of_nonneg_left hJx' hlam
    linarith

/-- Graph maximal monotonicity of $\partial I_{\overline{B}_r(0)} : X \to 2^{X^*}$ on any smooth
real normed space (`IsMaximalMonotoneGraphOnSpace`). -/
theorem isMaximalMonotoneGraphOnSpace_subdiffIndicatorClosedBall {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.IsSmoothNorm X] {r : ℝ} (hr : 0 ≤ r) :
    IsMaximalMonotoneGraphOnSpace (subdiffIndicatorClosedBall (X := X) r) := by
  rw [isMaximalMonotoneGraphOnSpace_def, isMaximalMonotoneGraphAlong_iff]
  refine ⟨fun {x₁ y₁} hy₁ {x₂ y₂} hy₂ ↦ ?_, fun {y₀ x₀} hall ↦ ?_⟩
  · rw [mem_subdiffIndicatorClosedBall_iff] at hy₁ hy₂
    have h1 := hy₁.2 x₂ hy₂.1
    have h2 := hy₂.2 x₁ hy₁.1
    simp [map_sub] at h1 h2
    simp only [ContinuousLinearMap.id_apply, sub_apply, map_sub]
    linarith
  · have hy₀_mem : y₀ ∈ Metric.closedBall (0 : X) r := by
      by_contra hy₀_not
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy₀_not
      have hy₀_pos : 0 < ‖y₀‖ := lt_of_le_of_lt hr hy₀_not
      by_cases hr0 : r = 0
      · have h0_mem : (0 : X) ∈ Metric.closedBall (0 : X) r := by
          rw [Metric.mem_closedBall, dist_self]; exact hr
        let f : StrongDual ℝ X := -NormedSpace.dualityMap ℝ (-y₀)
        have hfx_mem : x₀ + f ∈ subdiffIndicatorClosedBall r 0 := by
          rw [mem_subdiffIndicatorClosedBall_iff]
          refine ⟨h0_mem, fun x' hx' ↦ ?_⟩
          have hx'0 : x' = 0 := by
            rw [Metric.mem_closedBall, dist_zero_right, hr0, norm_le_zero_iff] at hx'
            exact hx'
          simp [hx'0]
        have hpos := hall hfx_mem
        simp only [f, ContinuousLinearMap.id_apply, add_sub_cancel_left, zero_sub, neg_apply,
          NormedSpace.dualityMap_apply_self, norm_neg, RCLike.ofReal_real_eq_id, id_eq] at hpos
        nlinarith
      · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        let c : ℝ := r / ‖y₀‖
        have hc_pos : 0 < c := div_pos hr_pos hy₀_pos
        let y_s : X := c • y₀
        have hy_s_norm : ‖y_s‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
          dsimp [c]
          exact div_mul_cancel₀ r hy₀_pos.ne'
        have hy_s_mem : y_s ∈ Metric.closedBall (0 : X) r :=
          Metric.mem_closedBall.mpr (by simp [dist_zero_right, hy_s_norm])
        have hlam_mem (lam : ℝ) (hlam : 0 ≤ lam) :
            lam • NormedSpace.dualityMap ℝ y₀ ∈ subdiffIndicatorClosedBall r y_s := by
          rw [mem_subdiffIndicatorClosedBall_iff]
          refine ⟨hy_s_mem, fun x' hx' ↦ ?_⟩
          have hx'n : ‖x'‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx'
          have hJy' : NormedSpace.dualityMap ℝ y₀ x' ≤ ‖y₀‖ * r := by
            calc
              NormedSpace.dualityMap ℝ y₀ x' ≤ |NormedSpace.dualityMap ℝ y₀ x'| := le_abs_self _
              _ ≤ ‖NormedSpace.dualityMap ℝ y₀‖ * ‖x'‖ :=
                (NormedSpace.dualityMap ℝ y₀).le_opNorm x'
              _ = ‖y₀‖ * ‖x'‖ := by rw [NormedSpace.norm_dualityMap]
              _ ≤ ‖y₀‖ * r := mul_le_mul_of_nonneg_left hx'n hy₀_pos.le
          have hJys : NormedSpace.dualityMap ℝ y₀ y_s = ‖y₀‖ * r := by
            simp only [y_s, map_smul, smul_eq_mul, NormedSpace.dualityMap_apply_self,
              RCLike.ofReal_real_eq_id, id_eq]
            dsimp [c]
            field_simp [hy₀_pos.ne']
          simp only [smul_apply, smul_eq_mul, map_sub]
          nlinarith
        have hdiff_eq : y_s - y₀ = ((r - ‖y₀‖) / ‖y₀‖) • y₀ := by
          dsimp [y_s, c]
          rw [sub_eq_add_neg, ← neg_one_smul ℝ y₀, ← add_smul]
          congr 1
          field_simp [hy₀_pos.ne']
          ring
        have hJ_diff : NormedSpace.dualityMap ℝ y₀ (y_s - y₀) = (r - ‖y₀‖) * ‖y₀‖ := by
          rw [hdiff_eq, map_smul, smul_eq_mul, NormedSpace.dualityMap_apply_self,
            RCLike.ofReal_real_eq_id, id_eq]
          field_simp [hy₀_pos.ne']
        have hneg_coef : (r - ‖y₀‖) * ‖y₀‖ < 0 :=
          mul_neg_of_neg_of_pos (sub_neg.mpr hy₀_not) hy₀_pos
        let lam : ℝ := (|x₀ (y_s - y₀)| + 1) / (-(r - ‖y₀‖) * ‖y₀‖)
        have hlam_pos : 0 < lam := div_pos (by positivity) (by linarith)
        have hpos := hall (hlam_mem lam hlam_pos.le)
        simp only [ContinuousLinearMap.id_apply, sub_apply, smul_apply, smul_eq_mul, hJ_diff]
          at hpos
        have hmul_lam : lam * ((r - ‖y₀‖) * ‖y₀‖) = -(|x₀ (y_s - y₀)| + 1) := by
          dsimp [lam]
          have hden : -(r - ‖y₀‖) * ‖y₀‖ ≠ 0 := by linarith
          calc
            ((|x₀ (y_s - y₀)| + 1) / (-(r - ‖y₀‖) * ‖y₀‖)) * ((r - ‖y₀‖) * ‖y₀‖) =
                -(((|x₀ (y_s - y₀)| + 1) / (-(r - ‖y₀‖) * ‖y₀‖)) *
                  (-(r - ‖y₀‖) * ‖y₀‖)) := by ring
            _ = -(|x₀ (y_s - y₀)| + 1) := by rw [div_mul_cancel₀ _ hden]
        have hx0_le : -x₀ (y_s - y₀) ≤ |x₀ (y_s - y₀)| := neg_le_abs _
        linarith
    rw [mem_subdiffIndicatorClosedBall_iff]
    refine ⟨hy₀_mem, fun x' hx' ↦ ?_⟩
    have h0_mem : (0 : StrongDual ℝ X) ∈ subdiffIndicatorClosedBall r x' :=
      mem_subdiffIndicatorClosedBall_iff.mpr ⟨hx', fun _ _ ↦ by simp⟩
    have hpos := hall h0_mem
    simp only [ContinuousLinearMap.id_apply, zero_sub, neg_apply, neg_nonneg] at hpos
    exact hpos

end IndicatorBall

/-! ### De Figueiredo's surjectivity proposition for pseudomonotone perturbations -/

section PseudomonotoneSurjectivity

/-- A single-valued operator $f : X \to X^*$ on a real normed space is *pseudomonotone*
(in the sense of Brézis and De Figueiredo) if it maps bounded sets to bounded sets and
whenever $u_n \rightharpoonup u_0$ weakly in $X$ with
$\limsup_{n \to \infty} \langle f(u_n), u_n - u_0 \rangle \le 0$, one has
$\langle f(u_0), u_0 - v \rangle \le \liminf_{n \to \infty} \langle f(u_n), u_n - v \rangle$
for every $v \in X$ and $f(u_n) \rightharpoonup^* f(u_0)$ in $X^*$. -/
def IsPseudomonotoneMap {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → StrongDual ℝ X) : Prop :=
  (∀ S : Set X, Bornology.IsBounded S → Bornology.IsBounded (f '' S)) ∧
  ∀ (u : ℕ → X) (u₀ : X),
    Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)) →
    (∀ C : ℝ, 0 < C → ∀ᶠ n in atTop, f (u n) (u n - u₀) < C) →
    (∀ v : X, ∀ c : ℝ, c < f u₀ (u₀ - v) → ∀ᶠ n in atTop, c < f (u n) (u n - v)) ∧
    Tendsto (fun n ↦ StrongDual.toWeakDual (f (u n))) atTop (𝓝 (StrongDual.toWeakDual (f u₀)))

private lemma continuous_approxDual_sub_of_pseudomonotone {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (F : BrowderTonFiltration X) {f : X → StrongDual ℝ X}
    (hf : IsPseudomonotoneMap f) (f₀ : StrongDual ℝ X) (n : ℕ) :
    Continuous (fun z : F.subspace n ↦
      F.approxDual (ContinuousLinearMap.id ℝ X) n (f (z : X) - f₀)) := by
  let g : F.subspace n → F.subspace n :=
    fun z ↦ F.approxDual (ContinuousLinearMap.id ℝ X) n (f (z : X) - f₀)
  have hcomp : Continuous ((F.subspaceEquiv n).symm ∘ g) := by
    refine continuous_iff_seqContinuous.mpr fun z hlim hztend ↦ ?_
    let b := stdOrthonormalBasis ℝ (F.hilbertSubspace n)
    have hcoord : ∀ i, Tendsto
        (fun k ↦ (b.repr ((F.subspaceEquiv n).symm (g (z k)))).ofLp i) atTop
        (𝓝 ((b.repr ((F.subspaceEquiv n).symm (g hlim))).ofLp i)) := by
      intro i
      have h_inner_eq (y : F.subspace n) :
          (b.repr ((F.subspaceEquiv n).symm (g y))).ofLp i =
            (f (y : X) - f₀) ((F.subspaceEquiv n (b i) : F.subspace n) : X) := by
        rw [b.repr_apply_apply, real_inner_comm]
        have h1 := F.hilbertInner_approxDual (ContinuousLinearMap.id ℝ X) n
          (f (y : X) - f₀) (F.subspaceEquiv n (b i))
        simp only [F.hilbertInner_def, ContinuousLinearMap.id_apply] at h1
        have heq_gy : (F.subspaceEquiv n).symm (g y) =
            F.approxDualHilbert (ContinuousLinearMap.id ℝ X) n (f (y : X) - f₀) := by
          dsimp [g]
          rw [F.approxDual_def]
          exact (F.subspaceEquiv n).symm_apply_apply _
        rw [heq_gy]
        simpa using h1
      simp_rw [h_inner_eq]
      have hz_amb : Tendsto (fun k ↦ ((z k : F.subspace n) : X)) atTop
          (𝓝 ((hlim : F.subspace n) : X)) :=
        (continuous_subtype_val.tendsto hlim).comp hztend
      have hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ X ((z k : F.subspace n) : X)) atTop
          (𝓝 (toWeakSpace ℝ X ((hlim : F.subspace n) : X))) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto).mpr fun φ ↦
          (φ.continuous.tendsto _).comp hz_amb
      have hzbdd : Bornology.IsBounded (Set.range fun k ↦ ((z k : F.subspace n) : X)) :=
        hz_amb.cauchySeq.isBounded_range
      obtain ⟨C₀, hC₀⟩ := (isBounded_iff_forall_norm_le).mp (hf.1 _ hzbdd)
      let C := max C₀ 0
      have hC0 : 0 ≤ C := le_max_right C₀ 0
      have hfnorm (k : ℕ) : ‖f ((z k : F.subspace n) : X)‖ ≤ C :=
        (hC₀ _ ⟨((z k : F.subspace n) : X), Set.mem_range_self k, rfl⟩).trans (le_max_left C₀ 0)
      have hlimsup : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
          f ((z k : F.subspace n) : X)
            (((z k : F.subspace n) : X) - ((hlim : F.subspace n) : X)) < ε := by
        intro ε hε
        have hdist_lim : Tendsto
            (fun k ↦ ‖((z k : F.subspace n) : X) - ((hlim : F.subspace n) : X)‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hz_amb
        have hball_ev :=
          hdist_lim.eventually (Iio_mem_nhds (div_pos hε (by positivity : 0 < C + 1)))
        filter_upwards [hball_ev] with k hk
        calc
          f ((z k : F.subspace n) : X)
              (((z k : F.subspace n) : X) - ((hlim : F.subspace n) : X)) ≤
              |f ((z k : F.subspace n) : X)
                (((z k : F.subspace n) : X) - ((hlim : F.subspace n) : X))| := le_abs_self _
          _ ≤ ‖f ((z k : F.subspace n) : X)‖ *
                ‖((z k : F.subspace n) : X) - ((hlim : F.subspace n) : X)‖ :=
              (f _).le_opNorm _
          _ ≤ C * ‖((z k : F.subspace n) : X) - ((hlim : F.subspace n) : X)‖ :=
              mul_le_mul_of_nonneg_right (hfnorm k) (norm_nonneg _)
          _ ≤ (C + 1) * ‖((z k : F.subspace n) : X) - ((hlim : F.subspace n) : X)‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hk (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      have hfwstar := (hf.2 _ _ hz_weak hlimsup).2
      have heval_f : Tendsto (fun k ↦
          f ((z k : F.subspace n) : X) ((F.subspaceEquiv n (b i) : F.subspace n) : X)) atTop
          (𝓝 (f ((hlim : F.subspace n) : X) ((F.subspaceEquiv n (b i) : F.subspace n) : X))) :=
        (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hfwstar)
          ((F.subspaceEquiv n (b i) : F.subspace n) : X)
      simpa only [sub_apply] using heval_f.sub tendsto_const_nhds
    have hsum_eq (v : F.hilbertSubspace n) :
        (∑ i, (b.repr v).ofLp i • b i) = v := b.sum_repr v
    have hlim_sum : Tendsto
        (fun k ↦ ∑ i, (b.repr ((F.subspaceEquiv n).symm (g (z k)))).ofLp i • b i) atTop
        (𝓝 (∑ i, (b.repr ((F.subspaceEquiv n).symm (g hlim))).ofLp i • b i)) := by
      have hgen : ∀ s : Finset (Fin (Module.finrank ℝ (F.hilbertSubspace n))),
          Tendsto (fun k ↦ ∑ i ∈ s, (b.repr ((F.subspaceEquiv n).symm (g (z k)))).ofLp i • b i)
            atTop (𝓝 (∑ i ∈ s, (b.repr ((F.subspaceEquiv n).symm (g hlim))).ofLp i • b i)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((hcoord a).smul_const (b a)).add ih
      exact hgen Finset.univ
    simpa only [Function.comp_def, hsum_eq] using hlim_sum
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    (F.subspaceEquiv n).continuous.comp hcomp

private lemma finiteDimBrouwerDegree_approxDuality_ball {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.IsUniformlySmooth X] (F : BrowderTonFiltration X)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    finiteDimBrouwerDegree
      (fun z : F.subspace n ↦ F.approxDuality (ContinuousLinearMap.id ℝ X) n (z : X))
      (F.slice n (Metric.ball (0 : X) r)) 0 = 1 := by
  let H : ℝ → F.subspace n → F.subspace n :=
    fun t z ↦ (1 - t) • z + t • F.approxDuality (ContinuousLinearMap.id ℝ X) n (z : X)
  have hH_cont : Continuous (Function.uncurry H) :=
    (((continuous_const.sub continuous_fst).smul continuous_snd).add
      (continuous_fst.smul
        (((F.continuous_approxDuality (ContinuousLinearMap.id ℝ X) n).comp
          continuous_subtype_val).comp continuous_snd)))
  have hadm : Dynamics.IsAdmissibleHomotopy H (F.slice n (Metric.ball (0 : X) r)) (fun _ ↦ 0) := by
    refine ⟨F.isOpen_slice n Metric.isOpen_ball, F.isBounded_slice n Metric.isBounded_ball,
      hH_cont.continuousOn, continuousOn_const, fun t ht ⟨z, hz_fr, hHz⟩ ↦ ?_⟩
    have hz_amb_fr : (z : X) ∈ frontier (Metric.ball (0 : X) r) :=
      F.frontier_slice_subset n Metric.isOpen_ball hz_fr
    rw [frontier_ball (0 : X) hr.ne', mem_sphere_zero_iff_norm] at hz_amb_fr
    have hz_ne : (z : X) ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_amb_fr; linarith
    have hinner := congrArg (fun u ↦ F.hilbertInner n u z) hHz
    rw [F.hilbertInner_zero_left] at hinner
    simp only [H, F.hilbertInner_add_left, F.hilbertInner_smul_left,
      F.hilbertInner_self_eq_hilbertNorm_sq, F.hilbertInner_approxDuality,
      ContinuousLinearMap.id_apply, NormedSpace.dualityMap_apply_self, hz_amb_fr,
      RCLike.ofReal_real_eq_id, id_eq] at hinner
    by_cases ht0 : t = 0
    · rw [ht0, sub_zero, one_mul, zero_mul, add_zero] at hinner
      have hzn0 : z = 0 := (F.hilbertNorm_eq_zero n).mp (sq_eq_zero_iff.mp hinner)
      exact hz_ne (congrArg Subtype.val hzn0)
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have h1 : 0 ≤ (1 - t) * F.hilbertNorm n z ^ 2 :=
        mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
      have h2 : 0 < t * r ^ 2 := mul_pos ht_pos (sq_pos_of_pos hr)
      linarith
  have hinv := finiteDimBrouwerDegree_homotopy_invariant hadm ⟨zero_le_one, le_rfl⟩
  have hH1 : H 1 = fun z : F.subspace n ↦
      F.approxDuality (ContinuousLinearMap.id ℝ X) n (z : X) := by ext z; simp [H]
  have hH0 : H 0 = id := by ext z; simp [H]
  rw [hH1, hH0] at hinv
  rw [hinv]
  exact finiteDimBrouwerDegree_id (F.isOpen_slice n Metric.isOpen_ball)
    (F.isBounded_slice n Metric.isBounded_ball) (Metric.mem_ball_self hr)

/-- **De Figueiredo's Surjectivity Proposition (1971)** (`main.tex` Proposition 3.2,
lines 532–615):
if $X$ is a separable, reflexive, uniformly convex and uniformly smooth real Banach space, $r > 0$,
and $f : X \to X^*$ is a pseudomonotone operator, then
$\mathrm{Rang}(\partial I_{\overline{B}_r(0)} + f) = X^*$. -/
theorem surjective_subdiffIndicatorClosedBall_add {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
    [NormedSpace.IsUniformlySmooth X] (F : BrowderTonFiltration X)
    {r : ℝ} (hr : 0 < r) {f : X → StrongDual ℝ X} (hf : IsPseudomonotoneMap f)
    (f₀ : StrongDual ℝ X) :
    ∃ (u : X) (g : StrongDual ℝ X), g ∈ subdiffIndicatorClosedBall r u ∧ g + f u = f₀ := by
  have hgal (n : ℕ) : ∃ (z : F.subspace n) (mu : ℝ),
      0 ≤ mu ∧ (z : X) ∈ Metric.closedBall (0 : X) r ∧
      (0 < mu → (z : X) ∈ Metric.sphere (0 : X) r) ∧
      F.approxDual (ContinuousLinearMap.id ℝ X) n (f (z : X) - f₀) +
        mu • F.approxDuality (ContinuousLinearMap.id ℝ X) n (z : X) = 0 := by
    let g_n : F.subspace n → F.subspace n :=
      fun z ↦ F.approxDual (ContinuousLinearMap.id ℝ X) n (f (z : X) - f₀)
    let H_n : ℝ → F.subspace n → F.subspace n :=
      fun t z ↦ (1 - t) • g_n z + t • F.approxDuality (ContinuousLinearMap.id ℝ X) n (z : X)
    have hg_cont : Continuous g_n := continuous_approxDual_sub_of_pseudomonotone F hf f₀ n
    have hH_cont : Continuous (Function.uncurry H_n) :=
      (((continuous_const.sub continuous_fst).smul (hg_cont.comp continuous_snd)).add
        (continuous_fst.smul
          (((F.continuous_approxDuality (ContinuousLinearMap.id ℝ X) n).comp
            continuous_subtype_val).comp continuous_snd)))
    by_cases hfr : ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ z ∈ frontier (F.slice n (Metric.ball (0 : X) r)), H_n t z = 0
    · obtain ⟨t, ht, z, hz_fr, hHz⟩ := hfr
      have hz_amb_fr : (z : X) ∈ frontier (Metric.ball (0 : X) r) :=
        F.frontier_slice_subset n Metric.isOpen_ball hz_fr
      rw [frontier_ball (0 : X) hr.ne'] at hz_amb_fr
      have hz_norm : ‖(z : X)‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz_amb_fr
      have ht1 : t ≠ 1 := by
        intro ht1_eq
        have hinner := congrArg (fun u ↦ F.hilbertInner n u z) hHz
        rw [F.hilbertInner_zero_left] at hinner
        simp only [H_n, ht1_eq, sub_self, zero_smul, zero_add, one_smul,
          F.hilbertInner_approxDuality, ContinuousLinearMap.id_apply,
          NormedSpace.dualityMap_apply_self, hz_norm,
          RCLike.ofReal_real_eq_id, id_eq] at hinner
        linarith [sq_pos_of_pos hr]
      have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
      let mu : ℝ := t / (1 - t)
      have hmu_nn : 0 ≤ mu := div_nonneg ht.1 h1t_pos.le
      refine ⟨z, mu, hmu_nn, Metric.sphere_subset_closedBall hz_amb_fr, fun _ ↦ hz_amb_fr, ?_⟩
      have hscale := congrArg (fun u ↦ (1 - t)⁻¹ • u) hHz
      simp only [H_n, smul_add, smul_smul, inv_mul_cancel₀ h1t_pos.ne', one_smul,
        smul_zero] at hscale
      simpa only [mu, div_eq_inv_mul, mul_comm (1 - t)⁻¹ t] using hscale
    · have hadm : Dynamics.IsAdmissibleHomotopy H_n
          (F.slice n (Metric.ball (0 : X) r)) (fun _ ↦ 0) :=
        ⟨F.isOpen_slice n Metric.isOpen_ball, F.isBounded_slice n Metric.isBounded_ball,
          hH_cont.continuousOn, continuousOn_const, fun t ht ⟨z, hz_fr, hHz⟩ ↦
            hfr ⟨t, ht, z, hz_fr, hHz⟩⟩
      have hinv := finiteDimBrouwerDegree_homotopy_invariant hadm ⟨zero_le_one, le_rfl⟩
      have hH1 : H_n 1 = fun z : F.subspace n ↦
          F.approxDuality (ContinuousLinearMap.id ℝ X) n (z : X) := by ext z; simp [H_n]
      have hH0 : H_n 0 = g_n := by ext z; simp [H_n]
      rw [hH1, hH0, finiteDimBrouwerDegree_approxDuality_ball F hr n] at hinv
      have hadm0 : Dynamics.IsAdmissibleTriple g_n (F.slice n (Metric.ball (0 : X) r)) 0 :=
        ⟨F.isOpen_slice n Metric.isOpen_ball, F.isBounded_slice n Metric.isBounded_ball,
          hg_cont.continuousOn, fun ⟨z, hz_fr, hgz⟩ ↦
            hfr ⟨0, ⟨le_rfl, zero_le_one⟩, z, hz_fr, by simpa [H_n] using hgz⟩⟩
      obtain ⟨z, hz_ball, hgz⟩ :=
        exists_mem_and_eq_of_finiteDimBrouwerDegree_ne_zero hadm0
          (by rw [← hinv]; exact one_ne_zero)
      refine ⟨z, 0, le_rfl, Metric.ball_subset_closedBall hz_ball,
        fun h0 ↦ absurd h0 (lt_irrefl 0), ?_⟩
      simpa [g_n] using hgz
  choose z mu hmu_nn hz_closed hz_sph hgal_eq using hgal
  obtain ⟨Cf₀, hCf₀⟩ := (isBounded_iff_forall_norm_le).mp
    (hf.1 (Metric.closedBall (0 : X) r) Metric.isBounded_closedBall)
  let Cf := max Cf₀ 0
  have hCf0 : 0 ≤ Cf := le_max_right Cf₀ 0
  have hfz_norm (n : ℕ) : ‖f (z n : X)‖ ≤ Cf :=
    (hCf₀ _ ⟨(z n : X), hz_closed n, rfl⟩).trans (le_max_left Cf₀ 0)
  let M_mu : ℝ := (Cf + ‖f₀‖) / r + 1
  have hM_mu_pos : 0 < M_mu := by positivity
  have hmu_le (n : ℕ) : mu n ≤ M_mu := by
    by_cases hmu0 : mu n = 0
    · rw [hmu0]; exact hM_mu_pos.le
    · have hmu_pos : 0 < mu n := lt_of_le_of_ne (hmu_nn n) (Ne.symm hmu0)
      have hzn_r : ‖(z n : X)‖ = r := by
        simpa [mem_sphere_zero_iff_norm] using hz_sph n hmu_pos
      have hinner := congrArg (fun u ↦ F.hilbertInner n u (z n)) (hgal_eq n)
      rw [F.hilbertInner_zero_left] at hinner
      simp only [F.hilbertInner_add_left, F.hilbertInner_smul_left, F.hilbertInner_approxDual,
        F.hilbertInner_approxDuality, ContinuousLinearMap.id_apply,
        NormedSpace.dualityMap_apply_self, hzn_r, sub_apply,
        RCLike.ofReal_real_eq_id, id_eq] at hinner
      have hbound_eval : (f₀ - f (z n : X)) (z n : X) ≤ (Cf + ‖f₀‖) * r := by
        calc
          (f₀ - f (z n : X)) (z n : X) ≤ |(f₀ - f (z n : X)) (z n : X)| := le_abs_self _
          _ ≤ ‖f₀ - f (z n : X)‖ * ‖(z n : X)‖ := (f₀ - f (z n : X)).le_opNorm _
          _ ≤ (‖f₀‖ + ‖f (z n : X)‖) * r := by
              rw [hzn_r]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) hr.le
          _ ≤ (Cf + ‖f₀‖) * r := by
              have hsum : ‖f₀‖ + ‖f (z n : X)‖ ≤ Cf + ‖f₀‖ := by
                linarith only [hfz_norm n]
              exact mul_le_mul_of_nonneg_right hsum hr.le
      have hmu_r2 : mu n * r ^ 2 ≤ (Cf + ‖f₀‖) * r := by
        simp only [sub_apply] at hbound_eval
        linarith
      have hmu_div : mu n ≤ (Cf + ‖f₀‖) / r := by
        rw [le_div_iff₀ hr]
        nlinarith [sq r]
      dsimp [M_mu]
      linarith
  obtain ⟨mu₀, hmu₀_mem, φ₁, hφ₁, hmu_tend⟩ :=
    isCompact_Icc.tendsto_subseq (fun n ↦ ⟨hmu_nn n, hmu_le n⟩)
  have hz_bdd : Bornology.IsBounded (Set.range fun k ↦ ((z (φ₁ k) : F.subspace (φ₁ k)) : X)) :=
    Metric.isBounded_closedBall.subset (Set.range_subset_iff.mpr fun k ↦ hz_closed (φ₁ k))
  obtain ⟨u₀, φ₂, hφ₂, hu_weak⟩ := exists_subseq_weak_uc hz_bdd
  set ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hmu_ψ : Tendsto (fun k ↦ mu (ψ k)) atTop (𝓝 mu₀) := hmu_tend.comp hφ₂.tendsto_atTop
  have hu₀_mem : u₀ ∈ Metric.closedBall (0 : X) r :=
    weakLimit_mem_closedBall (fun k ↦ hz_closed (ψ k)) hu_weak
  obtain ⟨w_seq, hw_mem, hw_tend⟩ := F.exists_seq_mem_subspace_tendsto u₀
  let K_op : ℝ := Cf + ‖f₀‖ + M_mu * r
  have hK_op : 0 ≤ K_op := by positivity
  have hop_norm (k : ℕ) :
      ‖f ((z (ψ k) : F.subspace (ψ k)) : X) - f₀ +
        mu (ψ k) • NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)‖ ≤ K_op := by
    have hzn : ‖((z (ψ k) : F.subspace (ψ k)) : X)‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_closed (ψ k)
    calc
      ‖f ((z (ψ k) : F.subspace (ψ k)) : X) - f₀ +
          mu (ψ k) • NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)‖ ≤
          ‖f ((z (ψ k) : F.subspace (ψ k)) : X) - f₀‖ +
          ‖mu (ψ k) • NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)‖ :=
        norm_add_le _ _
      _ ≤ (‖f ((z (ψ k) : F.subspace (ψ k)) : X)‖ + ‖f₀‖) +
          mu (ψ k) * ‖NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hmu_nn (ψ k))]
        exact add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (Cf + ‖f₀‖) + M_mu * r := by
        rw [NormedSpace.norm_dualityMap]
        exact add_le_add (by linarith only [hfz_norm (ψ k)])
          (mul_le_mul (hmu_le (ψ k)) hzn (norm_nonneg _) hM_mu_pos.le)
      _ = K_op := rfl
  have hgal_eval (k : ℕ) (v : F.subspace (ψ k)) :
      (f ((z (ψ k) : F.subspace (ψ k)) : X) - f₀ +
        mu (ψ k) • NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)) (v : X) = 0 := by
    have h0 := congrArg (fun u ↦ F.hilbertInner (ψ k) u v) (hgal_eq (ψ k))
    rw [F.hilbertInner_zero_left] at h0
    simpa only [F.hilbertInner_add_left, F.hilbertInner_smul_left, F.hilbertInner_approxDual,
      F.hilbertInner_approxDuality, ContinuousLinearMap.id_apply, add_apply, smul_apply,
      smul_eq_mul] using h0
  have hpairing_zero : Tendsto (fun k ↦
      (f ((z (ψ k) : F.subspace (ψ k)) : X) - f₀ +
        mu (ψ k) • NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X))
        (((z (ψ k) : F.subspace (ψ k)) : X) - u₀)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrem : Tendsto (fun k ↦ K_op * ‖w_seq (ψ k) - u₀‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ K_op) atTop (𝓝 K_op)).mul
        ((tendsto_iff_norm_sub_tendsto_zero.mp hw_tend).comp hψ.tendsto_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    let wk : F.subspace (ψ k) := ⟨w_seq (ψ k), hw_mem (ψ k)⟩
    have hdiff_sub : ((z (ψ k) : F.subspace (ψ k)) : X) - u₀ =
        (((z (ψ k) - wk : F.subspace (ψ k)) : X)) + (w_seq (ψ k) - u₀) := by
      simp only [wk, Submodule.coe_sub]; abel
    rw [hdiff_sub, map_add, hgal_eval k (z (ψ k) - wk), zero_add]
    exact ((f _ - f₀ + _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hop_norm k) (norm_nonneg _))
  have hlimsup_f : ∀ C : ℝ, 0 < C → ∀ᶠ k in atTop,
      f ((z (ψ k) : F.subspace (ψ k)) : X)
        (((z (ψ k) : F.subspace (ψ k)) : X) - u₀) < C := by
    intro C hC
    have hC3 : 0 < C / 3 := by positivity
    have hf₀_tend : Tendsto (fun k ↦ f₀ (((z (ψ k) : F.subspace (ψ k)) : X) - u₀))
        atTop (𝓝 0) := by
      have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak f₀
      have h1 : Tendsto (fun k ↦ f₀ ((z (φ₁ (φ₂ k)) : F.subspace _) : X) - f₀ u₀)
          atTop (𝓝 0) := by
        simpa only [sub_self] using hev.sub_const (f₀ u₀)
      simpa only [ψ, Function.comp_apply, map_sub] using h1
    have hJ0_tend : Tendsto (fun k ↦
        NormedSpace.dualityMap ℝ u₀ (((z (ψ k) : F.subspace (ψ k)) : X) - u₀)) atTop (𝓝 0) := by
      have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak
        (NormedSpace.dualityMap ℝ u₀)
      have h1 : Tendsto (fun k ↦
          NormedSpace.dualityMap ℝ u₀ ((z (φ₁ (φ₂ k)) : F.subspace _) : X) -
            NormedSpace.dualityMap ℝ u₀ u₀) atTop (𝓝 0) := by
        simpa only [sub_self] using hev.sub_const (NormedSpace.dualityMap ℝ u₀ u₀)
      simpa only [ψ, Function.comp_apply, map_sub] using h1
    have hmuJ0 : Tendsto (fun k ↦
        mu (ψ k) * NormedSpace.dualityMap ℝ u₀ (((z (ψ k) : F.subspace (ψ k)) : X) - u₀))
        atTop (𝓝 0) := by
      simpa using hmu_ψ.mul hJ0_tend
    filter_upwards [hpairing_zero.eventually (Iio_mem_nhds hC3),
      hf₀_tend.eventually (Iio_mem_nhds hC3),
      hmuJ0.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hC3))] with k hp hf0 hmJ
    have hmono_J : 0 ≤ (NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X) -
        NormedSpace.dualityMap ℝ u₀) (((z (ψ k) : F.subspace (ψ k)) : X) - u₀) := by
      rcases eq_or_ne ((z (ψ k) : F.subspace (ψ k)) : X) u₀ with hEq | hne
      · simp [hEq]
      · have hlt := NormedSpace.dualityMapP_strictMono (E := X) (by norm_num : (1 : ℝ) < 2) hne
        rw [NormedSpace.dualityMapP_two, NormedSpace.dualityMapP_two] at hlt
        exact hlt.le
    simp only [sub_apply, sub_nonneg] at hmono_J
    have hprod_le : mu (ψ k) * NormedSpace.dualityMap ℝ u₀
        (((z (ψ k) : F.subspace (ψ k)) : X) - u₀) ≤
        mu (ψ k) * NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)
          (((z (ψ k) : F.subspace (ψ k)) : X) - u₀) :=
      mul_le_mul_of_nonneg_left hmono_J (hmu_nn (ψ k))
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul] at hp
    linarith
  have hpseudo := hf.2 (fun k ↦ ((z (ψ k) : F.subspace (ψ k)) : X)) u₀ hu_weak hlimsup_f
  have hdense_eval (v : X) :
      Tendsto (fun k ↦ (f ((z (ψ k) : F.subspace (ψ k)) : X) - f₀ +
        mu (ψ k) • NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)) v)
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨v_seq, hv_mem, hv_tend⟩ := F.exists_seq_mem_subspace_tendsto v
    obtain ⟨M_v, hMv⟩ := (Metric.tendsto_atTop.mp hv_tend)
      (ε / (2 * (K_op + 1))) (div_pos hε (by positivity : (0 : ℝ) < 2 * (K_op + 1)))
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hψ.tendsto_atTop) M_v)
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hM_le : M_v ≤ ψ k := hK₀ k hk
    let vk : F.subspace (ψ k) := ⟨v_seq M_v, F.subspace_mono hM_le (hv_mem M_v)⟩
    have hv_eq : v = (vk : X) + (v - v_seq M_v) := by simp [vk]
    rw [Real.dist_eq, sub_zero, hv_eq, map_add, hgal_eval k vk, zero_add]
    have hdist_v : ‖v - v_seq M_v‖ < ε / (2 * (K_op + 1)) := by
      simpa [dist_comm, dist_eq_norm] using hMv M_v le_rfl
    calc
      |(f _ - f₀ + _) (v - v_seq M_v)| ≤ ‖f _ - f₀ + _‖ * ‖v - v_seq M_v‖ :=
        (f _ - f₀ + _).le_opNorm _
      _ ≤ K_op * ‖v - v_seq M_v‖ := mul_le_mul_of_nonneg_right (hop_norm k) (norm_nonneg _)
      _ ≤ (K_op + 1) * ‖v - v_seq M_v‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (K_op + 1) * (ε / (2 * (K_op + 1))) := mul_lt_mul_of_pos_left hdist_v (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : K_op + 1 ≠ 0)]
      _ < ε := half_lt_self hε
  by_cases hmu₀0 : mu₀ = 0
  · refine ⟨u₀, 0, mem_subdiffIndicatorClosedBall_iff.mpr ⟨hu₀_mem, fun _ _ ↦ by simp⟩, ?_⟩
    rw [zero_add]
    ext v
    have hev_f : Tendsto (fun k ↦ f ((z (ψ k) : F.subspace (ψ k)) : X) v) atTop (𝓝 (f u₀ v)) :=
      (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hpseudo.2) v
    have hmuJ_zero : Tendsto (fun k ↦
        mu (ψ k) * NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X) v)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrem : Tendsto (fun k ↦ |mu (ψ k)| * (r * ‖v‖)) atTop (𝓝 0) := by
        simpa [hmu₀0] using hmu_ψ.norm.mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ r * ‖v‖) atTop (𝓝 (r * ‖v‖)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hzn : ‖((z (ψ k) : F.subspace (ψ k)) : X)‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz_closed (ψ k)
      have hJv : |NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X) v| ≤ r * ‖v‖ := by
        calc
          |NormedSpace.dualityMap ℝ _ v| ≤ ‖NormedSpace.dualityMap ℝ _‖ * ‖v‖ :=
            (NormedSpace.dualityMap ℝ _).le_opNorm v
          _ = ‖((z (ψ k) : F.subspace (ψ k)) : X)‖ * ‖v‖ := by rw [NormedSpace.norm_dualityMap]
          _ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right hzn (norm_nonneg v)
      exact mul_le_mul_of_nonneg_left hJv (abs_nonneg _)
    have hlim_v : Tendsto (fun k ↦
        (f ((z (ψ k) : F.subspace (ψ k)) : X) - f₀ +
          mu (ψ k) • NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)) v)
        atTop (𝓝 (f u₀ v - f₀ v + 0)) := by
      simpa only [add_apply, sub_apply, smul_apply, smul_eq_mul] using
        (hev_f.sub tendsto_const_nhds).add hmuJ_zero
    have heq0 : f u₀ v - f₀ v + 0 = 0 := tendsto_nhds_unique hlim_v (hdense_eval v)
    linarith
  · have hmu₀_pos : 0 < mu₀ := lt_of_le_of_ne hmu₀_mem.1 (Ne.symm hmu₀0)
    have hJ_lim : Tendsto (fun k ↦
        NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)
          (((z (ψ k) : F.subspace (ψ k)) : X) - u₀)) atTop (𝓝 0) := by
      have hJ0 : Tendsto (fun k ↦
          NormedSpace.dualityMap ℝ u₀ (((z (ψ k) : F.subspace (ψ k)) : X) - u₀)) atTop (𝓝 0) := by
        have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak
          (NormedSpace.dualityMap ℝ u₀)
        have h1 : Tendsto (fun k ↦
            NormedSpace.dualityMap ℝ u₀ ((z (φ₁ (φ₂ k)) : F.subspace _) : X) -
              NormedSpace.dualityMap ℝ u₀ u₀) atTop (𝓝 0) := by
          simpa only [sub_self] using hev.sub_const (NormedSpace.dualityMap ℝ u₀ u₀)
        simpa only [ψ, Function.comp_apply, map_sub] using h1
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      have h_eta : 0 < (mu₀ / 2) * (ε / 2) := mul_pos (half_pos hmu₀_pos) hε2
      have h_eta3 : 0 < ((mu₀ / 2) * (ε / 2)) / 3 := by positivity
      have hf₀_tend : Tendsto (fun k ↦ f₀ (((z (ψ k) : F.subspace (ψ k)) : X) - u₀))
          atTop (𝓝 0) := by
        have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak f₀
        have h1 : Tendsto (fun k ↦ f₀ ((z (φ₁ (φ₂ k)) : F.subspace _) : X) - f₀ u₀)
            atTop (𝓝 0) := by
          simpa only [sub_self] using hev.sub_const (f₀ u₀)
        simpa only [ψ, Function.comp_apply, map_sub] using h1
      have hliminf_f := hpseudo.1 u₀ (-(((mu₀ / 2) * (ε / 2)) / 3)) (by simp [h_eta3])
      have hev_all : ∀ᶠ k in atTop,
          (mu₀ / 2 < mu (ψ k)) ∧
          ((f ((z (ψ k) : F.subspace (ψ k)) : X) - f₀ +
            mu (ψ k) • NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X))
            (((z (ψ k) : F.subspace (ψ k)) : X) - u₀) < ((mu₀ / 2) * (ε / 2)) / 3) ∧
          (f₀ (((z (ψ k) : F.subspace (ψ k)) : X) - u₀) < ((mu₀ / 2) * (ε / 2)) / 3) ∧
          (-(((mu₀ / 2) * (ε / 2)) / 3) <
            f ((z (ψ k) : F.subspace (ψ k)) : X) (((z (ψ k) : F.subspace (ψ k)) : X) - u₀)) ∧
          (-(ε / 2) < NormedSpace.dualityMap ℝ u₀ (((z (ψ k) : F.subspace (ψ k)) : X) - u₀)) :=
        (hmu_ψ.eventually (Ioi_mem_nhds (half_lt_self hmu₀_pos))).and
          ((hpairing_zero.eventually (Iio_mem_nhds h_eta3)).and
            ((hf₀_tend.eventually (Iio_mem_nhds h_eta3)).and
              (hliminf_f.and (hJ0.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hε2))))))
      rw [Filter.eventually_atTop] at hev_all
      obtain ⟨K₀, hK₀⟩ := hev_all
      refine ⟨K₀, fun k hk ↦ ?_⟩
      obtain ⟨hmu_gt, hp_k, hf₀_k, hf_k, hJ0_k⟩ := hK₀ k hk
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul] at hp_k hf_k
      have hmono_J : 0 ≤ (NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X) -
          NormedSpace.dualityMap ℝ u₀) (((z (ψ k) : F.subspace (ψ k)) : X) - u₀) := by
        rcases eq_or_ne ((z (ψ k) : F.subspace (ψ k)) : X) u₀ with hEq | hne
        · simp [hEq]
        · have hlt := NormedSpace.dualityMapP_strictMono (E := X) (by norm_num : (1 : ℝ) < 2) hne
          rw [NormedSpace.dualityMapP_two, NormedSpace.dualityMapP_two] at hlt
          exact hlt.le
      simp only [sub_apply, sub_nonneg] at hmono_J
      have hJ_low : -(ε / 2) <
          NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)
            (((z (ψ k) : F.subspace (ψ k)) : X) - u₀) := by linarith
      have hmuJ_up : mu (ψ k) * NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)
          (((z (ψ k) : F.subspace (ψ k)) : X) - u₀) < (mu₀ / 2) * (ε / 2) := by linarith
      have hJ_up : NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)
          (((z (ψ k) : F.subspace (ψ k)) : X) - u₀) < ε / 2 := by
        by_contra hnot
        push Not at hnot
        have hmul_ge : (mu₀ / 2) * (ε / 2) ≤
            mu (ψ k) * NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)
              (((z (ψ k) : F.subspace (ψ k)) : X) - u₀) :=
          mul_le_mul hmu_gt.le hnot hε2.le (hmu_nn (ψ k))
        linarith
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hJ_sub_lim : Tendsto (fun k ↦
        (NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X) -
          NormedSpace.dualityMap ℝ u₀) (((z (ψ k) : F.subspace (ψ k)) : X) - u₀))
        atTop (𝓝 0) := by
      have hJ0 : Tendsto (fun k ↦
          NormedSpace.dualityMap ℝ u₀ (((z (ψ k) : F.subspace (ψ k)) : X) - u₀)) atTop (𝓝 0) := by
        have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak
          (NormedSpace.dualityMap ℝ u₀)
        have h1 : Tendsto (fun k ↦
            NormedSpace.dualityMap ℝ u₀ ((z (φ₁ (φ₂ k)) : F.subspace _) : X) -
              NormedSpace.dualityMap ℝ u₀ u₀) atTop (𝓝 0) := by
          simpa only [sub_self] using hev.sub_const (NormedSpace.dualityMap ℝ u₀ u₀)
        simpa only [ψ, Function.comp_apply, map_sub] using h1
      simpa only [sub_apply, sub_self] using hJ_lim.sub hJ0
    have hu_norm_lim : Tendsto (fun k ↦ ((z (ψ k) : F.subspace (ψ k)) : X)) atTop (𝓝 u₀) :=
      tendsto_norm_of_dualityMap_sub_tendsto_zero hu_weak hJ_sub_lim
    have hev_mu_pos : ∀ᶠ k in atTop, 0 < mu (ψ k) := hmu_ψ.eventually (Ioi_mem_nhds hmu₀_pos)
    have hu₀_sph : u₀ ∈ Metric.sphere (0 : X) r :=
      Metric.isClosed_sphere.mem_of_tendsto hu_norm_lim
        (hev_mu_pos.mono fun k hk ↦ hz_sph (ψ k) hk)
    refine ⟨u₀, mu₀ • NormedSpace.dualityMap ℝ u₀, ?_, ?_⟩
    · rw [subdiffIndicatorClosedBall_of_mem_sphere hr hu₀_sph]
      exact ⟨mu₀, hmu₀_pos.le, rfl⟩
    · ext v
      have hev_f : Tendsto (fun k ↦ f ((z (ψ k) : F.subspace (ψ k)) : X) v) atTop (𝓝 (f u₀ v)) :=
        (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hpseudo.2) v
      have hJv : Tendsto (fun k ↦
          NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X) v)
          atTop (𝓝 (NormedSpace.dualityMap ℝ u₀ v)) :=
        ((isBoundedBilinearMap_apply.continuous.tendsto (NormedSpace.dualityMap ℝ u₀, v)).comp
          (((continuous_dualityMap.tendsto u₀).comp hu_norm_lim).prodMk_nhds tendsto_const_nhds))
      have hlim_v : Tendsto (fun k ↦
          (f ((z (ψ k) : F.subspace (ψ k)) : X) - f₀ +
            mu (ψ k) • NormedSpace.dualityMap ℝ ((z (ψ k) : F.subspace (ψ k)) : X)) v)
          atTop (𝓝 (f u₀ v - f₀ v + mu₀ * NormedSpace.dualityMap ℝ u₀ v)) := by
        simpa only [add_apply, sub_apply, smul_apply, smul_eq_mul] using
          (hev_f.sub tendsto_const_nhds).add (hmu_ψ.mul hJv)
      have heq0 : f u₀ v - f₀ v + mu₀ * NormedSpace.dualityMap ℝ u₀ v = 0 :=
        tendsto_nhds_unique hlim_v (hdense_eval v)
      simp only [add_apply, smul_apply, smul_eq_mul]
      linarith

end PseudomonotoneSurjectivity

/-! ### Browder's surjectivity theorem for demicontinuous monotone operators -/

section BrowderSurjectivity

/-- A single-valued operator $A : X \to X^*$ is *demicontinuous* if norm convergence $x_n \to x$
in $X$ implies weak$^*$ convergence $A(x_n) \rightharpoonup^* A(x)$ in $X^*$. -/
def IsDemicontinuous {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X → StrongDual ℝ X) : Prop :=
  ∀ (x : ℕ → X) (x₀ : X),
    Tendsto x atTop (𝓝 x₀) →
    Tendsto (fun n ↦ StrongDual.toWeakDual (A (x n))) atTop (𝓝 (StrongDual.toWeakDual (A x₀)))

@[simp, grind =] theorem isDemicontinuous_iff {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : X → StrongDual ℝ X} :
    IsDemicontinuous A ↔
      ∀ (x : ℕ → X) (x₀ : X),
        Tendsto x atTop (𝓝 x₀) →
        Tendsto (fun n ↦ StrongDual.toWeakDual (A (x n))) atTop
          (𝓝 (StrongDual.toWeakDual (A x₀))) := by
  unfold IsDemicontinuous; exact Iff.rfl

/-- **Minty's lemma**: every demicontinuous monotone single-valued operator $A : X \to X^*$ is
maximal monotone on $X$ (`IsMaximalMonotoneOnSpace`). -/
theorem isMaximalMonotoneOnSpace_of_isDemicontinuous_monotone {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : X → StrongDual ℝ X} (hdemi : IsDemicontinuous A)
    (hmono : IsMonotoneOnSpace (fun x : X ↦ ({A x} : Set (StrongDual ℝ X)))) :
    IsMaximalMonotoneOnSpace (fun x : X ↦ ({A x} : Set (StrongDual ℝ X))) := by
  rw [isMaximalMonotoneOnSpace_iff]
  refine ⟨⟨hmono, fun {y₀ x₀} hall ↦ ?_⟩, fun y ↦ singleton_nonempty _⟩
  rw [mem_singleton_iff]
  ext v
  have hge_v : x₀ v ≤ A y₀ v := by
    let y_seq : ℕ → X := fun n ↦ y₀ + ((1 : ℝ) / ((n : ℝ) + 1)) • v
    have hy_tend : Tendsto y_seq atTop (𝓝 y₀) := by
      have hsc : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • v) atTop (𝓝 (0 : X)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
      simpa [y_seq] using tendsto_const_nhds.add hsc
    have hwstar := hdemi y_seq y₀ hy_tend
    have heval : Tendsto (fun n ↦ A (y_seq n) v) atTop (𝓝 (A y₀ v)) :=
      (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hwstar) v
    have hnonneg (n : ℕ) : 0 ≤ (A (y_seq n) - x₀) v := by
      have h1 := hall (mem_singleton (A (y_seq n)))
      have hdiff : y_seq n - y₀ = ((1 : ℝ) / ((n : ℝ) + 1)) • v := by simp [y_seq]
      rw [ContinuousLinearMap.id_apply, hdiff, map_smul, smul_eq_mul] at h1
      exact nonneg_of_mul_nonneg_right h1 (by positivity)
    have hlim_sub : Tendsto (fun n ↦ (A (y_seq n) - x₀) v) atTop (𝓝 ((A y₀ - x₀) v)) := by
      simpa only [sub_apply] using heval.sub tendsto_const_nhds
    have h0 := ge_of_tendsto' hlim_sub hnonneg
    simp only [sub_apply, sub_nonneg] at h0
    exact h0
  have hge_neg : A y₀ v ≤ x₀ v := by
    let y_seq : ℕ → X := fun n ↦ y₀ + ((1 : ℝ) / ((n : ℝ) + 1)) • (-v)
    have hy_tend : Tendsto y_seq atTop (𝓝 y₀) := by
      have hsc : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • (-v)) atTop (𝓝 (0 : X)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (-v)
      simpa [y_seq] using tendsto_const_nhds.add hsc
    have hwstar := hdemi y_seq y₀ hy_tend
    have heval : Tendsto (fun n ↦ A (y_seq n) (-v)) atTop (𝓝 (A y₀ (-v))) :=
      (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hwstar) (-v)
    have hnonneg (n : ℕ) : 0 ≤ (A (y_seq n) - x₀) (-v) := by
      have h1 := hall (mem_singleton (A (y_seq n)))
      have hdiff : y_seq n - y₀ = ((1 : ℝ) / ((n : ℝ) + 1)) • (-v) := by simp [y_seq]
      rw [ContinuousLinearMap.id_apply, hdiff, map_smul, smul_eq_mul] at h1
      exact nonneg_of_mul_nonneg_right h1 (by positivity)
    have hlim_sub : Tendsto (fun n ↦ (A (y_seq n) - x₀) (-v)) atTop (𝓝 ((A y₀ - x₀) (-v))) := by
      simpa only [sub_apply] using heval.sub tendsto_const_nhds
    have h0 := ge_of_tendsto' hlim_sub hnonneg
    simp only [sub_apply, map_neg] at h0
    linarith
  exact le_antisymm hge_v hge_neg

/-- **Degree identity for regularized demicontinuous monotone operators**
(`main.tex` Equation (3.6), lines 637–650): for any demicontinuous monotone operator
$A : X \to X^*$ on a separable, reflexive, uniformly convex and uniformly smooth Banach space $X$,
every $\varepsilon > 0$, every target $y \in X^*$, and every radius $R > 0$ satisfying
$\|A(0) - y\| + 2 \le \min(\varepsilon, 1) R$,
$$\deg(A + \varepsilon J, B_R(0), y) = 1$$
(without requiring `IsBoundedMap`). -/
theorem maximalMonotoneDegreeAt_perturbDuality_eq_one {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
    [NormedSpace.IsUniformlySmooth X] (F : BrowderTonFiltration X)
    {A : X → StrongDual ℝ X} (hdemi : IsDemicontinuous A)
    (hmono : IsMonotoneOnSpace (fun x : X ↦ ({A x} : Set (StrongDual ℝ X))))
    {ε R : ℝ} (hε : 0 < ε) (hR_pos : 0 < R) (y : StrongDual ℝ X)
    (hR_coerc : ‖A 0 - y‖ + 2 ≤ min ε 1 * R) :
    maximalMonotoneDegreeAt F (ContinuousLinearMap.id ℝ X)
      (perturbDuality (ContinuousLinearMap.id ℝ X)
        (fun x : X ↦ ({A x} : Set (StrongDual ℝ X))) ε)
      (Metric.ball (0 : X) R) y = 1 := by
  have hA_max : IsMaximalMonotoneOnSpace (fun x : X ↦ ({A x} : Set (StrongDual ℝ X))) :=
    isMaximalMonotoneOnSpace_of_isDemicontinuous_monotone hdemi hmono
  let T_y : X → Set (StrongDual ℝ X) := shiftDual (fun x : X ↦ ({A x} : Set (StrongDual ℝ X))) y
  have hTy_max : IsMaximalMonotoneOnSpace T_y :=
    isMaximalMonotoneAlong_shiftDual_iff.mpr hA_max
  let T_eps : X → Set (StrongDual ℝ X) :=
    perturbDuality (ContinuousLinearMap.id ℝ X) T_y ε
  have hTeps_eq : shiftDual
      (perturbDuality (ContinuousLinearMap.id ℝ X)
        (fun x : X ↦ ({A x} : Set (StrongDual ℝ X))) ε) y = T_eps := by
    ext x g
    simp only [T_eps, T_y, mem_shiftDual_iff, mem_perturbDuality_iff,
      ContinuousLinearMap.id_apply, mem_singleton_iff]
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [← h]; abel
  rw [maximalMonotoneDegreeAt_def, hTeps_eq]
  have hTeps_max : IsMaximalMonotoneOnSpace T_eps :=
    isMaximalMonotoneOnSpace_perturbDuality hTy_max hε
  have hhom_gap : (0 : StrongDual ℝ X) ∉
      closure (setImage (fun p : Set.Icc (0 : ℝ) 1 × X ↦
        affineDualityHomotopy T_eps p.1.1 p.2)
        (Set.univ ×ˢ frontier (Metric.ball (0 : X) R))) := by
    rw [frontier_ball (0 : X) hR_pos.ne']
    have hsub : setImage (fun p : Set.Icc (0 : ℝ) 1 × X ↦
        affineDualityHomotopy T_eps p.1.1 p.2)
        (Set.univ ×ˢ Metric.sphere (0 : X) R) ⊆ (Metric.ball (0 : StrongDual ℝ X) 1)ᶜ := by
      intro g hg
      obtain ⟨p, hp_mem, hg_hom⟩ := mem_setImage_iff.mp hg
      obtain ⟨ustar, hustar, rfl⟩ := mem_affineDualityHomotopy_iff.mp hg_hom
      have hzn : ‖p.2‖ = R := mem_sphere_zero_iff_norm.mp hp_mem.2
      have hustar_eq : ustar = A p.2 - y + ε • NormedSpace.dualityMap ℝ p.2 := by
        rw [mem_perturbDuality_iff, ContinuousLinearMap.id_apply] at hustar
        have hsh : ustar - ε • NormedSpace.dualityMap ℝ p.2 = A p.2 - y := by
          simpa [T_y, shiftDual_apply] using hustar
        exact eq_add_of_sub_eq hsh
      rw [hustar_eq, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
      have hmono0 : 0 ≤ (A p.2 - A 0) p.2 := by
        have hm := hmono (mem_singleton (A p.2)) (mem_singleton (A 0))
        simpa only [ContinuousLinearMap.id_apply, sub_zero] using hm
      have hA0_bound : -(‖A 0 - y‖ * R) ≤ (A 0 - y) p.2 := by
        have ha : |(A 0 - y) p.2| ≤ ‖A 0 - y‖ * ‖p.2‖ := by
          simpa only [Real.norm_eq_abs] using (A 0 - y).le_opNorm p.2
        rw [hzn] at ha
        linarith [(abs_le.mp ha).1]
      have hpair : R ≤ ((1 - p.1.1) • (A p.2 - y + ε • NormedSpace.dualityMap ℝ p.2) +
          p.1.1 • NormedSpace.dualityMap ℝ p.2) p.2 := by
        simp only [add_apply, smul_apply, smul_eq_mul, NormedSpace.dualityMap_apply_self, hzn,
          RCLike.ofReal_real_eq_id, id_eq]
        have hsplit : (A p.2 - y) p.2 = (A p.2 - A 0) p.2 + (A 0 - y) p.2 := by
          simp only [sub_apply]; ring
        have hterm1 : (1 - p.1.1) * (-(‖A 0 - y‖ * R)) ≤ (1 - p.1.1) * (A p.2 - y) p.2 := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr p.1.2.2)
        have hterm2 : -(‖A 0 - y‖ * R) ≤ (1 - p.1.1) * (-(‖A 0 - y‖ * R)) := by
          have h1_le : 1 - p.1.1 ≤ 1 := by linarith only [p.1.2.1]
          have hneg_rhs : -(‖A 0 - y‖ * R) ≤ 0 :=
            neg_nonpos.mpr (mul_nonneg (norm_nonneg (A 0 - y)) hR_pos.le)
          simpa only [one_mul] using mul_le_mul_of_nonpos_right h1_le hneg_rhs
        have hcoef_ge : min ε 1 ≤ (1 - p.1.1) * ε + p.1.1 := by
          have ha : (1 - p.1.1) * min ε 1 ≤ (1 - p.1.1) * ε :=
            mul_le_mul_of_nonneg_left (min_le_left ε 1) (sub_nonneg.mpr p.1.2.2)
          have hb : p.1.1 * min ε 1 ≤ p.1.1 * 1 :=
            mul_le_mul_of_nonneg_left (min_le_right ε 1) p.1.2.1
          linarith
        have hquad : min ε 1 * R ^ 2 ≤ ((1 - p.1.1) * ε + p.1.1) * R ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef_ge (sq_nonneg R)
        have hcoerc_R2 : (‖A 0 - y‖ + 2) * R ≤ min ε 1 * R ^ 2 := by
          calc
            (‖A 0 - y‖ + 2) * R ≤ (min ε 1 * R) * R :=
              mul_le_mul_of_nonneg_right hR_coerc hR_pos.le
            _ = min ε 1 * R ^ 2 := by ring
        have hexp_lhs : (1 - p.1.1) * ((A p.2 - y) p.2 + ε * R ^ 2) + p.1.1 * R ^ 2 =
            (1 - p.1.1) * (A p.2 - y) p.2 + ((1 - p.1.1) * ε + p.1.1) * R ^ 2 := by ring
        have hexp_rhs : -(‖A 0 - y‖ * R) + (‖A 0 - y‖ + 2) * R = R + R := by ring
        linarith only [hterm1, hterm2, hquad, hcoerc_R2, hexp_lhs, hexp_rhs, hR_pos]
      have hle : R ≤ ‖(1 - p.1.1) • (A p.2 - y + ε • NormedSpace.dualityMap ℝ p.2) +
          p.1.1 • NormedSpace.dualityMap ℝ p.2‖ * R := by
        calc
          R ≤ ((1 - p.1.1) • (A p.2 - y + ε • NormedSpace.dualityMap ℝ p.2) +
              p.1.1 • NormedSpace.dualityMap ℝ p.2) p.2 := hpair
          _ ≤ |((1 - p.1.1) • (A p.2 - y + ε • NormedSpace.dualityMap ℝ p.2) +
              p.1.1 • NormedSpace.dualityMap ℝ p.2) p.2| := le_abs_self _
          _ ≤ ‖(1 - p.1.1) • (A p.2 - y + ε • NormedSpace.dualityMap ℝ p.2) +
              p.1.1 • NormedSpace.dualityMap ℝ p.2‖ * ‖p.2‖ :=
            ((1 - p.1.1) • (A p.2 - y + ε • NormedSpace.dualityMap ℝ p.2) +
              p.1.1 • NormedSpace.dualityMap ℝ p.2).le_opNorm p.2
          _ = ‖(1 - p.1.1) • (A p.2 - y + ε • NormedSpace.dualityMap ℝ p.2) +
              p.1.1 • NormedSpace.dualityMap ℝ p.2‖ * R := by rw [hzn]
      nlinarith
    exact fun hcl ↦ closure_minimal hsub Metric.isOpen_ball.isClosed_compl hcl
      (Metric.mem_ball_self zero_lt_one)
  have hadm : IsAdmissibleMonotoneHomotopy (ContinuousLinearMap.id ℝ X)
      (affineDualityHomotopy T_eps) (Metric.ball (0 : X) R) :=
    isAdmissibleMonotoneHomotopy_affineDuality hTeps_max hhom_gap
  have hdeg_eq := maximalMonotoneDegree_homotopy_invariant F (isBoundedBelowCLM_id X)
    Metric.isOpen_ball Metric.isBounded_ball hadm ⟨zero_le_one, le_rfl⟩
  rw [affineDualityHomotopy_zero,
    affineDualityHomotopy_one_of_nonempty (isMaximalMonotoneOnSpace_iff.mp hTeps_max).2,
    maximalMonotoneDegree_dualityMap F Metric.isOpen_ball Metric.isBounded_ball
      (Metric.mem_ball_self hR_pos)] at hdeg_eq
  exact hdeg_eq.symm

/-- **Browder's Surjectivity Theorem (1976)** (`main.tex` Theorem 3.3, lines 620–653):
if $X$ is a reflexive, uniformly convex and uniformly smooth real Banach space,
$A : X \to X^*$ is a demicontinuous monotone map, and $A^{-1}$ is locally bounded (for every
$f \in X^*$ there is a neighborhood $V \ni f$ whose preimage $A^{-1}(V)$ is bounded), then $A$
is surjective (without requiring `IsBoundedMap` or separability). -/
theorem surjective_of_demicontinuous_monotone_locallyBoundedPreimage {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
    [NormedSpace.IsUniformlySmooth X]
    {A : X → StrongDual ℝ X} (hdemi : IsDemicontinuous A)
    (hmono : IsMonotoneOnSpace (fun x : X ↦ ({A x} : Set (StrongDual ℝ X))))
    (hinv_bdd : ∀ f : StrongDual ℝ X, ∃ V ∈ 𝓝 f, Bornology.IsBounded (A ⁻¹' V)) :
    Function.Surjective A := by
  have hA_max : IsMaximalMonotoneOnSpace (fun x : X ↦ ({A x} : Set (StrongDual ℝ X))) :=
    isMaximalMonotoneOnSpace_of_isDemicontinuous_monotone hdemi hmono
  have hpert_surj : ∀ (y : StrongDual ℝ X) (ε : ℝ), 0 < ε →
      ∃ u : X, A u + ε • NormedSpace.dualityMap ℝ u = y := by
    intro y ε hε
    obtain ⟨u, hu⟩ := surjective_perturbDuality_of_isMaximalMonotoneOnSpace hA_max hε y
    rw [mem_perturbDuality_iff, ContinuousLinearMap.id_apply, mem_singleton_iff] at hu
    exact ⟨u, (eq_add_of_sub_eq hu).symm⟩
  have h_loc_open : ∀ y₀ ∈ Set.range A, ∃ δ > 0, Metric.ball y₀ δ ⊆ Set.range A := by
    rintro y₀ ⟨u₀, rfl⟩
    obtain ⟨V, hV, hVbdd⟩ := hinv_bdd (A u₀)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hV
    obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hVbdd
    let B_bound : ℝ := max R₀ 0 + 3 * ‖u₀‖ + 1
    have hB_pos : 0 < B_bound := by positivity
    refine ⟨δ₀ / 4, by positivity, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    let eps_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have heps_pos (k : ℕ) : 0 < eps_seq k := by dsimp [eps_seq]; positivity
    choose u_seq hu_eq using fun k : ℕ ↦ hpert_surj y (eps_seq k) (heps_pos k)
    have hu_bdd_k (k : ℕ) : ‖u_seq k‖ ≤ B_bound := by
      by_cases huk_le : ‖u_seq k‖ ≤ 3 * ‖u₀‖ + 1
      · have hm : 0 ≤ max R₀ 0 := le_max_right R₀ 0
        dsimp [B_bound]; linarith only [huk_le, hm]
      · rw [not_le] at huk_le
        have hdiff_pos : 0 < ‖u_seq k‖ - ‖u₀‖ := by linarith only [huk_le, norm_nonneg u₀]
        have hsum_le : ‖u_seq k‖ + ‖u₀‖ ≤ 2 * (‖u_seq k‖ - ‖u₀‖) := by linarith only [huk_le]
        have hmono_u : 0 ≤ (A (u_seq k) - A u₀) (u_seq k - u₀) := by
          have hm := hmono (mem_singleton (A (u_seq k))) (mem_singleton (A u₀))
          simpa only [ContinuousLinearMap.id_apply] using hm
        have hAu : A (u_seq k) = y - eps_seq k • NormedSpace.dualityMap ℝ (u_seq k) :=
          eq_sub_of_add_eq (hu_eq k)
        have hpair_J : eps_seq k * ‖u_seq k‖ ^ 2 ≤
            (y - A u₀) (u_seq k - u₀) + eps_seq k * NormedSpace.dualityMap ℝ (u_seq k) u₀ := by
          have h1 : 0 ≤ (y - eps_seq k • NormedSpace.dualityMap ℝ (u_seq k) - A u₀)
              (u_seq k - u₀) := by
            rwa [← hAu]
          simp only [sub_apply, smul_apply, smul_eq_mul, map_sub,
            NormedSpace.dualityMap_apply_self, RCLike.ofReal_real_eq_id, id_eq] at h1 ⊢
          linarith only [h1]
        have hy_Au : (y - A u₀) (u_seq k - u₀) ≤ (δ₀ / 4) * (‖u_seq k‖ + ‖u₀‖) := by
          calc
            (y - A u₀) (u_seq k - u₀) ≤ |(y - A u₀) (u_seq k - u₀)| := le_abs_self _
            _ ≤ ‖y - A u₀‖ * ‖u_seq k - u₀‖ := (y - A u₀).le_opNorm _
            _ ≤ (δ₀ / 4) * (‖u_seq k‖ + ‖u₀‖) :=
                mul_le_mul hy.le (norm_sub_le _ _) (norm_nonneg _) (by positivity)
        have hJu₀ : NormedSpace.dualityMap ℝ (u_seq k) u₀ ≤ ‖u_seq k‖ * ‖u₀‖ := by
          calc
            NormedSpace.dualityMap ℝ (u_seq k) u₀ ≤
                |NormedSpace.dualityMap ℝ (u_seq k) u₀| := le_abs_self _
            _ ≤ ‖NormedSpace.dualityMap ℝ (u_seq k)‖ * ‖u₀‖ :=
                (NormedSpace.dualityMap ℝ (u_seq k)).le_opNorm u₀
            _ = ‖u_seq k‖ * ‖u₀‖ := by rw [NormedSpace.norm_dualityMap]
        have heps_le_half : eps_seq k * ‖u_seq k‖ ≤ δ₀ / 2 := by
          have hprod : (eps_seq k * ‖u_seq k‖) * (‖u_seq k‖ - ‖u₀‖) ≤
              (δ₀ / 2) * (‖u_seq k‖ - ‖u₀‖) := by
            have hmul_e : eps_seq k * NormedSpace.dualityMap ℝ (u_seq k) u₀ ≤
                eps_seq k * (‖u_seq k‖ * ‖u₀‖) :=
              mul_le_mul_of_nonneg_left hJu₀ (heps_pos k).le
            have h2 : (δ₀ / 4) * (‖u_seq k‖ + ‖u₀‖) ≤ (δ₀ / 2) * (‖u_seq k‖ - ‖u₀‖) := by
              calc
                (δ₀ / 4) * (‖u_seq k‖ + ‖u₀‖) ≤
                    (δ₀ / 4) * (2 * (‖u_seq k‖ - ‖u₀‖)) :=
                  mul_le_mul_of_nonneg_left hsum_le (by positivity)
                _ = (δ₀ / 2) * (‖u_seq k‖ - ‖u₀‖) := by ring
            have heq_ring : (eps_seq k * ‖u_seq k‖) * (‖u_seq k‖ - ‖u₀‖) =
                eps_seq k * ‖u_seq k‖ ^ 2 - eps_seq k * (‖u_seq k‖ * ‖u₀‖) := by ring
            linarith only [hpair_J, hy_Au, hmul_e, h2, heq_ring]
          exact le_of_mul_le_mul_right hprod hdiff_pos
        have hAu_y : ‖A (u_seq k) - y‖ ≤ δ₀ / 2 := by
          have hsub : A (u_seq k) - y = -(eps_seq k • NormedSpace.dualityMap ℝ (u_seq k)) := by
            rw [hAu]; abel
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (heps_pos k).le,
            NormedSpace.norm_dualityMap]
          exact heps_le_half
        have hAu_A0 : ‖A (u_seq k) - A u₀‖ < δ₀ := by
          have htri : ‖A (u_seq k) - A u₀‖ ≤ ‖A (u_seq k) - y‖ + ‖y - A u₀‖ := by
            simpa using norm_add_le (A (u_seq k) - y) (y - A u₀)
          linarith only [htri, hAu_y, hy, hδ₀_pos]
        have hmem_V : u_seq k ∈ A ⁻¹' V :=
          hδ₀_sub (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
        have hmem_cb : u_seq k ∈ Metric.closedBall (0 : X) R₀ := hR₀ hmem_V
        rw [Metric.mem_closedBall, dist_zero_right] at hmem_cb
        have hR_le : R₀ ≤ max R₀ 0 := le_max_left R₀ 0
        have hu₀_nn : 0 ≤ ‖u₀‖ := norm_nonneg u₀
        dsimp [B_bound]; linarith only [hmem_cb, hR_le, hu₀_nn]
    have hu_seq_bdd : Bornology.IsBounded (Set.range u_seq) :=
      isBounded_iff_forall_norm_le.mpr ⟨B_bound, by rintro _ ⟨k, rfl⟩; exact hu_bdd_k k⟩
    obtain ⟨u_lim, φ, hφ_mono, hu_weak⟩ := exists_subseq_weak_uc hu_seq_bdd
    have hAu_tend_y : Tendsto (fun k ↦ A (u_seq (φ k))) atTop (𝓝 y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnonneg (k : ℕ) : 0 ≤ ‖A (u_seq (φ k)) - y‖ := norm_nonneg _
      have hupper (k : ℕ) : ‖A (u_seq (φ k)) - y‖ ≤ eps_seq (φ k) * B_bound := by
        have hAu : A (u_seq (φ k)) - y =
            -(eps_seq (φ k) • NormedSpace.dualityMap ℝ (u_seq (φ k))) := by
          rw [eq_sub_of_add_eq (hu_eq (φ k))]; abel
        rw [hAu, norm_neg, norm_smul, Real.norm_of_nonneg (heps_pos (φ k)).le,
          NormedSpace.norm_dualityMap]
        exact mul_le_mul_of_nonneg_left (hu_bdd_k (φ k)) (heps_pos (φ k)).le
      have heps_tend : Tendsto (fun k ↦ eps_seq (φ k) * B_bound) atTop (𝓝 0) := by
        have h1 : Tendsto eps_seq atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using (h1.comp hφ_mono.tendsto_atTop).mul_const B_bound
      exact squeeze_zero hnonneg hupper heps_tend
    refine ⟨u_lim, ?_⟩
    have hy_mem : y ∈ ({A u_lim} : Set (StrongDual ℝ X)) := by
      refine (isMaximalMonotoneOnSpace_iff.mp hA_max).1.2 fun {w wstar} hwstar ↦ ?_
      rw [mem_singleton_iff] at hwstar
      subst hwstar
      rw [ContinuousLinearMap.id_apply]
      have hlim_pair : Tendsto (fun k ↦ (A w - A (u_seq (φ k))) (w - u_seq (φ k)))
          atTop (𝓝 ((A w - y) (w - u_lim))) := by
        have hsplit (k : ℕ) : (A w - A (u_seq (φ k))) (w - u_seq (φ k)) =
            (A w - y) (w - u_seq (φ k)) + (y - A (u_seq (φ k))) (w - u_seq (φ k)) := by
          simp only [sub_apply]; ring
        simp_rw [hsplit]
        have ht1 : Tendsto (fun k ↦ (A w - y) (w - u_seq (φ k)))
            atTop (𝓝 ((A w - y) (w - u_lim))) := by
          have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak (A w - y)
          have hsub : Tendsto (fun k ↦ (A w - y) w - (A w - y) (u_seq (φ k)))
              atTop (𝓝 ((A w - y) w - (A w - y) u_lim)) := tendsto_const_nhds.sub hev
          simpa only [map_sub] using hsub
        have ht2 : Tendsto (fun k ↦ (y - A (u_seq (φ k))) (w - u_seq (φ k))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnn (k : ℕ) : 0 ≤ ‖(y - A (u_seq (φ k))) (w - u_seq (φ k))‖ := norm_nonneg _
          have hup (k : ℕ) : ‖(y - A (u_seq (φ k))) (w - u_seq (φ k))‖ ≤
              ‖A (u_seq (φ k)) - y‖ * (‖w‖ + B_bound) := by
            rw [Real.norm_eq_abs]
            calc
              |(y - A (u_seq (φ k))) (w - u_seq (φ k))| ≤
                  ‖y - A (u_seq (φ k))‖ * ‖w - u_seq (φ k)‖ := (y - A (u_seq (φ k))).le_opNorm _
              _ = ‖A (u_seq (φ k)) - y‖ * ‖w - u_seq (φ k)‖ := by rw [norm_sub_rev]
              _ ≤ ‖A (u_seq (φ k)) - y‖ * (‖w‖ + B_bound) :=
                  mul_le_mul_of_nonneg_left
                    ((norm_sub_le _ _).trans (add_le_add_right (hu_bdd_k (φ k)) _))
                    (norm_nonneg _)
          have hlim0 : Tendsto (fun k ↦ ‖A (u_seq (φ k)) - y‖ * (‖w‖ + B_bound)) atTop (𝓝 0) := by
            simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hAu_tend_y).mul_const (‖w‖ + B_bound)
          exact squeeze_zero hnn hup hlim0
        simpa only [add_zero] using ht1.add ht2
      refine ge_of_tendsto' hlim_pair fun k ↦ ?_
      have hm := hmono (mem_singleton (A w)) (mem_singleton (A (u_seq (φ k))))
      simpa only [ContinuousLinearMap.id_apply] using hm
    exact (mem_singleton_iff.mp hy_mem).symm
  have hopen_range : IsOpen (Set.range A) := Metric.isOpen_iff.mpr h_loc_open
  have hclosed_range : IsClosed (Set.range A) := by
    refine IsSeqClosed.isClosed fun f y₀ hf htend ↦ ?_
    choose x_seq hx_eq using hf
    obtain ⟨V, hV, hVbdd⟩ := hinv_bdd y₀
    obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hVbdd
    have hev_V : ∀ᶠ n in atTop, A (x_seq n) ∈ V := by
      have htA : Tendsto (fun n ↦ A (x_seq n)) atTop (𝓝 y₀) := by simpa only [hx_eq] using htend
      exact htA hV
    rw [Filter.eventually_atTop] at hev_V
    obtain ⟨N, hN⟩ := hev_V
    let B₀ : ℝ := max R₀ 0
    have hB₀_nn : 0 ≤ B₀ := le_max_right R₀ 0
    have hx'_bdd (k : ℕ) : ‖x_seq (k + N)‖ ≤ B₀ := by
      have hmem : x_seq (k + N) ∈ Metric.closedBall (0 : X) R₀ :=
        hR₀ (hN (k + N) (Nat.le_add_left N k))
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left R₀ 0)
    have hx'_seq_bdd : Bornology.IsBounded (Set.range fun k ↦ x_seq (k + N)) :=
      isBounded_iff_forall_norm_le.mpr ⟨B₀, by rintro _ ⟨k, rfl⟩; exact hx'_bdd k⟩
    obtain ⟨u_lim, φ, hφ_mono, hu_weak⟩ := exists_subseq_weak_uc hx'_seq_bdd
    have hAx_tend : Tendsto (fun k ↦ A (x_seq (φ k + N))) atTop (𝓝 y₀) := by
      have htA : Tendsto (fun n ↦ A (x_seq n)) atTop (𝓝 y₀) := by simpa only [hx_eq] using htend
      have hshift : Tendsto (fun k : ℕ ↦ φ k + N) atTop atTop :=
        (tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
      exact htA.comp hshift
    refine ⟨u_lim, ?_⟩
    have hy₀_mem : y₀ ∈ ({A u_lim} : Set (StrongDual ℝ X)) := by
      refine (isMaximalMonotoneOnSpace_iff.mp hA_max).1.2 fun {w wstar} hwstar ↦ ?_
      rw [mem_singleton_iff] at hwstar
      subst hwstar
      rw [ContinuousLinearMap.id_apply]
      have hlim_pair : Tendsto (fun k ↦ (A w - A (x_seq (φ k + N))) (w - x_seq (φ k + N)))
          atTop (𝓝 ((A w - y₀) (w - u_lim))) := by
        have hsplit (k : ℕ) : (A w - A (x_seq (φ k + N))) (w - x_seq (φ k + N)) =
            (A w - y₀) (w - x_seq (φ k + N)) +
              (y₀ - A (x_seq (φ k + N))) (w - x_seq (φ k + N)) := by
          simp only [sub_apply]; ring
        simp_rw [hsplit]
        have ht1 : Tendsto (fun k ↦ (A w - y₀) (w - x_seq (φ k + N)))
            atTop (𝓝 ((A w - y₀) (w - u_lim))) := by
          have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak (A w - y₀)
          have hsub : Tendsto (fun k ↦ (A w - y₀) w - (A w - y₀) (x_seq (φ k + N)))
              atTop (𝓝 ((A w - y₀) w - (A w - y₀) u_lim)) := tendsto_const_nhds.sub hev
          simpa only [map_sub] using hsub
        have ht2 : Tendsto (fun k ↦ (y₀ - A (x_seq (φ k + N))) (w - x_seq (φ k + N)))
            atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnn (k : ℕ) : 0 ≤ ‖(y₀ - A (x_seq (φ k + N))) (w - x_seq (φ k + N))‖ := norm_nonneg _
          have hup (k : ℕ) : ‖(y₀ - A (x_seq (φ k + N))) (w - x_seq (φ k + N))‖ ≤
              ‖A (x_seq (φ k + N)) - y₀‖ * (‖w‖ + B₀) := by
            rw [Real.norm_eq_abs]
            calc
              |(y₀ - A (x_seq (φ k + N))) (w - x_seq (φ k + N))| ≤
                  ‖y₀ - A (x_seq (φ k + N))‖ * ‖w - x_seq (φ k + N)‖ :=
                (y₀ - A (x_seq (φ k + N))).le_opNorm _
              _ = ‖A (x_seq (φ k + N)) - y₀‖ * ‖w - x_seq (φ k + N)‖ := by rw [norm_sub_rev]
              _ ≤ ‖A (x_seq (φ k + N)) - y₀‖ * (‖w‖ + B₀) :=
                  mul_le_mul_of_nonneg_left
                    ((norm_sub_le _ _).trans (add_le_add_right (hx'_bdd (φ k)) _))
                    (norm_nonneg _)
          have hlim0 : Tendsto (fun k ↦ ‖A (x_seq (φ k + N)) - y₀‖ * (‖w‖ + B₀))
              atTop (𝓝 0) := by
            simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hAx_tend).mul_const (‖w‖ + B₀)
          exact squeeze_zero hnn hup hlim0
        simpa only [add_zero] using ht1.add ht2
      refine ge_of_tendsto' hlim_pair fun k ↦ ?_
      have hm := hmono (mem_singleton (A w)) (mem_singleton (A (x_seq (φ k + N))))
      simpa only [ContinuousLinearMap.id_apply] using hm
    exact (mem_singleton_iff.mp hy₀_mem).symm
  have huniv : Set.range A = Set.univ :=
    IsClopen.eq_univ ⟨hclosed_range, hopen_range⟩ ⟨A 0, 0, rfl⟩
  exact Set.range_eq_univ.mp huniv

end BrowderSurjectivity

end Papers.arxiv_1805_07335
