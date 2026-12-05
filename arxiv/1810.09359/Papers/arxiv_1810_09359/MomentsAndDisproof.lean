module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiwei Zhang, "Weighted Super Poincare
   Inequalities for Infinite-Dimensional Extension of the Dirichlet Distribution",
   arXiv:1810.09359, https://arxiv.org/abs/1810.09359. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_09359.Disintegration
public import PaperLib.Probability.MarkovProcess.SuperPoincare
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coordinate Moments and Formal Disproofs of Theorems 3.1 and 4.1

This module evaluates the exact coordinate moments and weighted first- and second-type
Dirichlet forms on coordinate functions under `infiniteDirichletMeasure`, establishes joint
non-vacuity of the standing hypotheses, and proves formal disproofs of Theorems 3.1
(`\label{weight}`, `main.tex:180-190`) and 4.1 (`\label{weight2}`, `main.tex:245-300`) from
Weiwei Zhang (`arXiv:1810.09359`).

## Main results

* `coordBlock3`, `map_coordBlock3_infiniteDirichletMeasure`: 3-block coordinate marginal
  `(y_k, |y|_1 - y_k, 1 - |y|_1) ~ D(α_k, remParam α {k}, α_∞)`.
* `tailBlock3`, `map_tailBlock3_infiniteDirichletMeasure`: 3-block tail marginal
  `(1 - ∑_{r ≥ 0} y_{n+r}, y_k, ∑_{r ≥ 0} y_{n+r} - y_k)` for `n ≤ k`.
* `integral_coord_infiniteDirichletMeasure`, `integral_coord_sq_infiniteDirichletMeasure`,
  `weightedFirstTypeFormInf_coord_eq`, `integrable_weightedSecondType_coord`,
  `weightedSecondTypeFormInf_coord_eq`: closed-form moments and Dirichlet form evaluations.
* `witnessAlpha`, `witnessGammaOne`, `witnessGammaGrow`, `standingHypotheses_nonempty_thm3_1`,
  `standingHypotheses_nonempty_thm4_1`: explicit parameter witnesses and non-vacuity.
* `thm3_1_disproof_fixed_r_any_beta`, `thm3_1_threshold_uninhabited_small_r`,
  `theorem_3_1_weight_disproof`, `theorem_3_1_weight_disproof_unbounded_gamma`,
  `theorem_3_1_weight_disproof_superPoincare`, `thm4_1_disproof_small_r_any_beta`,
  `thm4_1_threshold_uninhabited_small_r`, `theorem_4_1_weight2_disproof_literal`,
  `theorem_4_1_weight2_disproof_proof_variant`: standard-Lean-axiom refutations of the literal
  claims and threshold variants of Theorems 3.1 and 4.1.
-/

public section

noncomputable section

open scoped Topology ENNReal
open Filter MeasureTheory ProbabilityTheory Set Finset

namespace Papers.arxiv_1810_09359

private theorem fin3Cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i :=
  match i with
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-! ### 3-block marginals under `infiniteDirichletMeasure` -/

/-- Residual parameter sum outside a finite index set `I` is strictly positive whenever all
parameters are positive and summable. -/
theorem remParam_pos {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α) (I : Finset ℕ) :
    0 < remParam α I := by
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset I
  have hs : insert j I \ I = {j} := by
    ext k
    simp [hj]
  have hdiff := remParam_sdiff hα hsum (Finset.subset_insert j I)
  rw [hs, Finset.sum_singleton] at hdiff
  linarith [remParam_nonneg hα (insert j I), hα j]

/-- Three-block summary `(y_k, ∑' i, y_i - y_k, 1 - |y|_1)` of a point on `InfiniteSimplex`. -/
def coordBlock3 (k : ℕ) (y : InfiniteSimplex) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![y.coord k, (∑' i, y.coord i) - y.coord k, y.oneSubNorm]

theorem coordBlock3_def (k : ℕ) (y : InfiniteSimplex) :
    coordBlock3 k y = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![y.coord k, (∑' i, y.coord i) - y.coord k, y.oneSubNorm] := by
  simp only [coordBlock3]

@[simp]
theorem coordBlock3_apply (k : ℕ) (y : InfiniteSimplex) (j : Fin 3) :
    coordBlock3 k y j = ![y.coord k, (∑' i, y.coord i) - y.coord k, y.oneSubNorm] j := by
  simp only [coordBlock3, PiLp.continuousLinearEquiv_symm_apply]

@[fun_prop]
theorem continuous_coordBlock3 (k : ℕ) : Continuous (coordBlock3 k) := by
  have hc (i : ℕ) : Continuous fun y : InfiniteSimplex ↦ y.coord i :=
    InfiniteSimplex.continuous_coord i
  have hts : Continuous fun y : InfiniteSimplex ↦ ∑' i, y.coord i :=
    InfiniteSimplex.continuous_tsum_coord
  have hsub : Continuous InfiniteSimplex.oneSubNorm := InfiniteSimplex.continuous_oneSubNorm
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi (fin3Cases ?_ ?_ ?_)) <;> [dsimp; dsimp; dsimp] <;> fun_prop

@[fun_prop]
theorem measurable_coordBlock3 (k : ℕ) : Measurable (coordBlock3 k) :=
  (continuous_coordBlock3 k).measurable

/-- Pushforward law of `coordBlock3 k` under `infiniteDirichletMeasure`. -/
theorem map_coordBlock3_infiniteDirichletMeasure {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) (k : ℕ) :
    (infiniteDirichletMeasure α αInf hα hsum hαInf).map (coordBlock3 k) =
      TauCeti.Probability.dirichletMeasure ![α k, remParam α {k}, αInf] := by
  let μ := infiniteDirichletMeasure α αInf hα hsum hαInf
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_infiniteDirichletMeasure α αInf hα hsum hαInf
  let φm : ℕ → InfiniteSimplex → EuclideanSpace ℝ (Fin 3) := fun m y ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![y.coord k, (∑ i ∈ range (k + m + 2), y.coord i) - y.coord k,
        1 - ∑ i ∈ range (k + m + 2), y.coord i]
  let am : ℕ → Fin 3 → ℝ := fun m ↦
    ![α k, (∑ i ∈ range (k + m + 2), α i) - α k, (∑' r, α (k + m + 2 + r)) + αInf]
  let a : Fin 3 → ℝ := ![α k, remParam α {k}, αInf]
  have hφm_cont (m : ℕ) : Continuous (φm m) := by
    have hc (i : ℕ) : Continuous fun y : InfiniteSimplex ↦ y.coord i :=
      InfiniteSimplex.continuous_coord i
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi (fin3Cases ?_ ?_ ?_)) <;> [dsimp; dsimp; dsimp] <;> fun_prop
  have hφ_tend (y : InfiniteSimplex) : Tendsto (fun m ↦ φm m y) atTop (𝓝 (coordBlock3 k y)) := by
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _).comp
      (tendsto_pi_nhds.2 (fin3Cases ?_ ?_ ?_))
    · exact tendsto_const_nhds
    · have hS : Tendsto (fun m ↦ ∑ i ∈ range (k + m + 2), y.coord i) atTop
          (𝓝 (∑' i, y.coord i)) := by
        have h1 := y.summable_coord.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (k + 2))
        refine h1.congr fun m ↦ ?_
        rw [Function.comp_apply, show m + (k + 2) = k + m + 2 by omega]
      simpa [coordBlock3_apply] using hS.sub tendsto_const_nhds
    · have hS : Tendsto (fun m ↦ ∑ i ∈ range (k + m + 2), y.coord i) atTop
          (𝓝 (∑' i, y.coord i)) := by
        have h1 := y.summable_coord.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (k + 2))
        refine h1.congr fun m ↦ ?_
        rw [Function.comp_apply, show m + (k + 2) = k + m + 2 by omega]
      simpa [coordBlock3_apply, InfiniteSimplex.oneSubNorm_def] using tendsto_const_nhds.sub hS
  have sum_filter_ne_eq (M : ℕ) (hkM : k < M) (u : ℕ → ℝ) :
      (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 ≠ k), u i.1) =
        (∑ i ∈ range M, u i) - u k := by
    have hfilt : Finset.univ.filter (fun i : Fin M ↦ i.1 ≠ k) =
        Finset.univ.erase ⟨k, hkM⟩ := by
      ext i
      simp [Fin.ext_iff]
    rw [hfilt]
    have hadd := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin M)))
      (f := fun i : Fin M ↦ u i.1) (Finset.mem_univ ⟨k, hkM⟩)
    rw [Fin.sum_univ_eq_sum_range u M] at hadd
    linarith
  have ham_pos (m : ℕ) : ∀ j : Fin 3, 0 < am m j := by
    refine fin3Cases ?_ ?_ ?_
    · exact hα k
    · change 0 < (∑ i ∈ range (k + m + 2), α i) - α k
      rw [← sum_filter_ne_eq (k + m + 2) (by omega) α]
      exact Finset.sum_pos (fun i _ ↦ hα i.1) ⟨⟨k + 1, by omega⟩, by simp⟩
    · exact add_pos_of_nonneg_of_pos (tsum_nonneg fun _ ↦ (hα _).le) hαInf
  have ha_pos : ∀ j : Fin 3, 0 < a j :=
    fin3Cases (hα k) (remParam_pos hα hsum {k}) hαInf
  have ha_tend : ∀ j : Fin 3, Tendsto (fun m ↦ am m j) atTop (𝓝 (a j)) := by
    refine fin3Cases ?_ ?_ ?_
    · exact tendsto_const_nhds
    · have hS : Tendsto (fun m ↦ ∑ i ∈ range (k + m + 2), α i) atTop (𝓝 (∑' i, α i)) := by
        have h1 := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (k + 2))
        refine h1.congr fun m ↦ ?_
        rw [Function.comp_apply, show m + (k + 2) = k + m + 2 by omega]
      have hrem : (∑' i, α i) - α k = remParam α {k} := by
        have hadd := remParam_add_sum hα hsum {k}
        rw [Finset.sum_singleton] at hadd
        linarith
      change Tendsto (fun m ↦ (∑ i ∈ range (k + m + 2), α i) - α k) atTop (𝓝 (remParam α {k}))
      rw [← hrem]
      exact hS.sub tendsto_const_nhds
    · have ht : Tendsto (fun m ↦ ∑' r, α (k + m + 2 + r)) atTop (𝓝 0) := by
        have h1 := (tendsto_tail_tsum_zero hsum).comp (tendsto_add_atTop_nat (k + 2))
        refine h1.congr fun m ↦ tsum_congr fun r ↦ ?_
        dsimp only
        exact congrArg α (by omega)
      simpa [am, a] using ht.add tendsto_const_nhds
  have hmarg (m : ℕ) : μ.map (φm m) = TauCeti.Probability.dirichletMeasure (am m) := by
    let M := k + m + 2
    have hkM : k < M := by omega
    let B0 : Finset (Fin (M + 1)) := {(⟨k, hkM⟩ : Fin M).castSucc}
    let B1 : Finset (Fin (M + 1)) :=
      (Finset.univ.filter (fun i : Fin M ↦ i.1 ≠ k)).image Fin.castSucc
    let B2 : Finset (Fin (M + 1)) := {Fin.last M}
    let B : Fin 3 → Finset (Fin (M + 1)) := ![B0, B1, B2]
    have hBne : ∀ j : Fin 3, (B j).Nonempty := fin3Cases
      ⟨(⟨k, hkM⟩ : Fin M).castSucc, Finset.mem_singleton_self _⟩
      ⟨(⟨k + 1, by omega⟩ : Fin M).castSucc,
        Finset.mem_image_of_mem _ (by simp)⟩
      ⟨Fin.last M, Finset.mem_singleton_self _⟩
    have hdisj01 : Disjoint B0 B1 := by
      rw [Finset.disjoint_left]
      intro r hr0 hr1
      simp only [B0, B1, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hr0 hr1
      rcases hr1 with ⟨u, hu, rfl⟩
      have hval := congrArg Fin.val hr0
      simp only [Fin.val_castSucc] at hval
      exact hu hval
    have hdisj02 : Disjoint B0 B2 := by
      rw [Finset.disjoint_left]
      intro r hr0 hr2
      simp only [B0, B2, Finset.mem_singleton] at hr0 hr2
      exact Fin.castSucc_ne_last _ (hr0.symm.trans hr2)
    have hdisj12 : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [B1, B2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hr1 hr2
      rcases hr1 with ⟨u, _, rfl⟩
      exact Fin.castSucc_ne_last u hr2
    have hBdisj : Pairwise (Function.onFun Disjoint B) :=
      fin3Cases
        (fin3Cases (fun h ↦ absurd rfl h) (fun _ ↦ hdisj01) (fun _ ↦ hdisj02))
        (fin3Cases (fun _ ↦ hdisj01.symm) (fun h ↦ absurd rfl h) (fun _ ↦ hdisj12))
        (fin3Cases (fun _ ↦ hdisj02.symm) (fun _ ↦ hdisj12.symm) (fun h ↦ absurd rfl h))
    have hBcov (r : Fin (M + 1)) : ∃ j : Fin 3, r ∈ B j := by
      refine Fin.lastCases ⟨2, Finset.mem_singleton_self _⟩ (fun i ↦ ?_) r
      by_cases hi : i.1 = k
      · refine ⟨0, ?_⟩
        have heq : i = ⟨k, hkM⟩ := Fin.ext hi
        simp [B, B0, heq]
      · exact ⟨1, Finset.mem_image_of_mem _ (by simp [hi])⟩
    have hlift : (μ.map (InfiniteSimplex.truncCoord M)).map (liftSimplexCoord M) =
        TauCeti.Probability.dirichletMeasure
          (appendParam M (fun i : Fin M ↦ α i.1) ((∑' r, α (M + r)) + αInf)) := by
      rw [map_truncCoord_infiniteDirichletMeasure hα hsum hαInf M,
        map_liftSimplexCoord_finiteDirichletMeasure]
    have hcomp : φm m = blockSum B ∘ liftSimplexCoord M ∘ InfiniteSimplex.truncCoord M := by
      funext y
      ext j
      simp only [Function.comp_apply, blockSum_apply]
      revert j
      refine fin3Cases ?_ ?_ ?_
      · simp only [φm, PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_zero, B, B0,
          Finset.sum_singleton, liftSimplexCoord_castSucc, InfiniteSimplex.truncCoord_apply]
      · simp only [φm, PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, B, B1]
        rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)]
        simp_rw [liftSimplexCoord_castSucc, InfiniteSimplex.truncCoord_apply]
        exact (sum_filter_ne_eq M hkM y.coord).symm
      · simp [φm, B, B2, Fin.sum_univ_eq_sum_range, M]
    rw [hcomp, ← Measure.map_map (measurable_blockSum B)
        ((measurable_liftSimplexCoord M).comp (InfiniteSimplex.measurable_truncCoord M)),
      ← Measure.map_map (measurable_liftSimplexCoord M) (InfiniteSimplex.measurable_truncCoord M),
      hlift, dirichletPartitionProperty B hBne hBdisj hBcov
        (appendParam_pos (fun i ↦ hα i.1)
          (add_pos_of_nonneg_of_pos (tsum_nonneg fun _ ↦ (hα _).le) hαInf))]
    congr 1
    funext j
    revert j
    refine fin3Cases ?_ ?_ ?_
    · simp only [B, B0, am, Matrix.cons_val_zero, Finset.sum_singleton, appendParam_castSucc]
    · simp only [B, B1, am, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)]
      simp_rw [appendParam_castSucc]
      exact sum_filter_ne_eq M hkM α
    · simp [B, B2, am, M]
  exact dirichlet_weak_limit_eq hφm_cont (continuous_coordBlock3 k) hφ_tend
    ham_pos ha_pos ha_tend hmarg

private theorem tsum_shift_coord_eq (n : ℕ) (y : InfiniteSimplex) :
    ∑' r : ℕ, y.coord (n + r) = (∑' i : ℕ, y.coord i) - ∑ i ∈ range n, y.coord i := by
  have hadd := y.summable_coord.sum_add_tsum_nat_add n
  simp_rw [add_comm _ n] at hadd
  linarith

/-- Three-block tail summary `(1 - ∑_{r ≥ 0} y_{n+r}, y_k, ∑_{r ≥ 0} y_{n+r} - y_k)` on
`InfiniteSimplex`. -/
def tailBlock3 (n k : ℕ) (y : InfiniteSimplex) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![1 - ∑' r, y.coord (n + r), y.coord k, (∑' r, y.coord (n + r)) - y.coord k]

theorem tailBlock3_def (n k : ℕ) (y : InfiniteSimplex) :
    tailBlock3 n k y = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![1 - ∑' r, y.coord (n + r), y.coord k, (∑' r, y.coord (n + r)) - y.coord k] := by
  simp only [tailBlock3]

@[simp]
theorem tailBlock3_apply (n k : ℕ) (y : InfiniteSimplex) (j : Fin 3) :
    tailBlock3 n k y j =
      ![1 - ∑' r, y.coord (n + r), y.coord k, (∑' r, y.coord (n + r)) - y.coord k] j := by
  simp only [tailBlock3, PiLp.continuousLinearEquiv_symm_apply]

@[fun_prop]
theorem continuous_tailBlock3 (n k : ℕ) : Continuous (tailBlock3 n k) := by
  have htail : Continuous fun y : InfiniteSimplex ↦ ∑' r : ℕ, y.coord (n + r) := by
    simp_rw [tsum_shift_coord_eq n]
    have hc (i : ℕ) : Continuous fun y : InfiniteSimplex ↦ y.coord i :=
      InfiniteSimplex.continuous_coord i
    have hts : Continuous fun y : InfiniteSimplex ↦ ∑' i, y.coord i :=
      InfiniteSimplex.continuous_tsum_coord
    fun_prop
  have hck : Continuous fun y : InfiniteSimplex ↦ y.coord k := InfiniteSimplex.continuous_coord k
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi (fin3Cases ?_ ?_ ?_)) <;> [dsimp; dsimp; dsimp] <;> fun_prop

@[fun_prop]
theorem measurable_tailBlock3 (n k : ℕ) : Measurable (tailBlock3 n k) :=
  (continuous_tailBlock3 n k).measurable

/-- Pushforward law of `tailBlock3 n k` under `infiniteDirichletMeasure` for `n ≤ k`. -/
theorem map_tailBlock3_infiniteDirichletMeasure {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) {n k : ℕ} (hnk : n ≤ k) :
    (infiniteDirichletMeasure α αInf hα hsum hαInf).map (tailBlock3 n k) =
      TauCeti.Probability.dirichletMeasure
        ![(∑ i ∈ range n, α i) + αInf, α k, remParam (fun r ↦ α (n + r)) {k - n}] := by
  let μ₁ := mu1 α αInf n
  let μ₂ := mu2Inf α αInf hα hsum hαInf n
  have _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_mu1 hα hαInf n
  have _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_mu2Inf α αInf hα hsum hαInf n
  let perm : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let ePerm := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
  have hcomp_ae : (tailBlock3 n k ∘ fun p : (Fin n → ℝ) × InfiniteSimplex ↦ T_map n p.1 p.2) =ᵐ[
      μ₁.prod μ₂] fun p ↦ ePerm (coordBlock3 (k - n) p.2) := by
    have hae1 : ∀ᵐ p ∂(μ₁.prod μ₂), p.1 ∈ finiteSimplex n :=
      Measure.quasiMeasurePreserving_fst.ae (by
        change ∀ᵐ x ∂mu1 α αInf n, x ∈ finiteSimplex n
        rw [mu1_def]
        exact ae_mem_finiteSimplex _ _)
    filter_upwards [hae1] with ⟨x, y⟩ hx
    have htail : ∑' r : ℕ, (T_map n x y).coord (n + r) = ∑' r : ℕ, y.coord r := by
      refine tsum_congr fun r ↦ ?_
      rw [coord_T_map_of_mem hx y (n + r), dite_eq_right (by omega)]
      simp
    have hkcoord : (T_map n x y).coord k = y.coord (k - n) := by
      rw [coord_T_map_of_mem hx y k, dite_eq_right (not_lt.2 hnk)]
    ext j
    revert j
    refine fin3Cases ?_ ?_ ?_ <;>
      simp [ePerm, LinearIsometryEquiv.piLpCongrLeft_apply, perm, tailBlock3_apply,
        coordBlock3_apply, htail, hkcoord, InfiniteSimplex.oneSubNorm_def]
  rw [← map_T_map_prod_infiniteDirichletMeasure hα hsum hαInf n,
    Measure.map_map (measurable_tailBlock3 n k) (measurable_T_map n),
    Measure.map_congr hcomp_ae,
    show (fun p : (Fin n → ℝ) × InfiniteSimplex ↦ ePerm (coordBlock3 (k - n) p.2)) =
      (ePerm ∘ coordBlock3 (k - n)) ∘ Prod.snd from rfl,
    ← Measure.map_map (ePerm.continuous.measurable.comp (measurable_coordBlock3 (k - n)))
      measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul,
    ← Measure.map_map ePerm.continuous.measurable (measurable_coordBlock3 (k - n))]
  dsimp only [μ₂]
  rw [mu2Inf_def, map_coordBlock3_infiniteDirichletMeasure,
    TauCeti.Probability.map_reindex_dirichletMeasure]
  congr 1
  funext j
  revert j
  refine fin3Cases ?_ ?_ ?_ <;> simp [perm, Nat.add_sub_cancel' hnk]

/-! ### Exact coordinate moments and Dirichlet form evaluations -/

private theorem gamma_div_add_one {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1) / Real.Gamma x = x := by
  rw [Real.Gamma_add_one hx.ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hx).ne']

private theorem gamma_div_add_two {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 2) / Real.Gamma x = x * (x + 1) := by
  rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
    Real.Gamma_add_one hx.ne']
  have hG : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  field_simp

private theorem gamma_div_add_zero {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + ((0 : ℕ) : ℝ)) / Real.Gamma x = 1 := by
  rw [Nat.cast_zero, add_zero, div_self (Real.Gamma_pos_of_pos hx).ne']

private theorem gamma_inv_add_one {A : ℝ} (hA : 0 < A) :
    Real.Gamma A / Real.Gamma (A + 1) = 1 / A := by
  rw [Real.Gamma_add_one hA.ne']
  have hG : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos hA).ne'
  field_simp

private theorem gamma_inv_add_two {A : ℝ} (hA : 0 < A) :
    Real.Gamma A / Real.Gamma (A + 2) = 1 / (A * (A + 1)) := by
  rw [show A + 2 = (A + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
    Real.Gamma_add_one hA.ne']
  have hG : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos hA).ne'
  field_simp

private theorem dirichlet_fin3_eval0 {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    ∫ z : EuclideanSpace ℝ (Fin 3), z 0 ∂TauCeti.Probability.dirichletMeasure a =
      a 0 / (∑ i, a i) := by
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hpow : (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) =
      fun z ↦ ∏ i : Fin 3, z i ^ (![1, 0, 0] : Fin 3 → ℕ) i := by
    funext z; rw [Fin.prod_univ_three]; simp
  have hsumk : ∑ i : Fin 3, ((![1, 0, 0] : Fin 3 → ℕ) i : ℝ) = 1 := by
    rw [Fin.sum_univ_three]; norm_num
  rw [hpow, TauCeti.Probability.integral_prod_pow_dirichletMeasure ha ![1, 0, 0],
    hsumk, Fin.prod_univ_three, gamma_inv_add_one hA]
  change (1 / ∑ i, a i) *
      ((Real.Gamma (a 0 + ((1 : ℕ) : ℝ)) / Real.Gamma (a 0)) *
       (Real.Gamma (a 1 + ((0 : ℕ) : ℝ)) / Real.Gamma (a 1)) *
       (Real.Gamma (a 2 + ((0 : ℕ) : ℝ)) / Real.Gamma (a 2))) = _
  rw [Nat.cast_one, gamma_div_add_one (ha 0), gamma_div_add_zero (ha 1),
    gamma_div_add_zero (ha 2)]
  ring

private theorem dirichlet_fin3_eval1 {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    ∫ z : EuclideanSpace ℝ (Fin 3), z 1 ∂TauCeti.Probability.dirichletMeasure a =
      a 1 / (∑ i, a i) := by
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hpow : (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) =
      fun z ↦ ∏ i : Fin 3, z i ^ (![0, 1, 0] : Fin 3 → ℕ) i := by
    funext z; rw [Fin.prod_univ_three]; simp
  have hsumk : ∑ i : Fin 3, ((![0, 1, 0] : Fin 3 → ℕ) i : ℝ) = 1 := by
    rw [Fin.sum_univ_three]; norm_num
  rw [hpow, TauCeti.Probability.integral_prod_pow_dirichletMeasure ha ![0, 1, 0],
    hsumk, Fin.prod_univ_three, gamma_inv_add_one hA]
  change (1 / ∑ i, a i) *
      ((Real.Gamma (a 0 + ((0 : ℕ) : ℝ)) / Real.Gamma (a 0)) *
       (Real.Gamma (a 1 + ((1 : ℕ) : ℝ)) / Real.Gamma (a 1)) *
       (Real.Gamma (a 2 + ((0 : ℕ) : ℝ)) / Real.Gamma (a 2))) = _
  rw [gamma_div_add_zero (ha 0), Nat.cast_one, gamma_div_add_one (ha 1),
    gamma_div_add_zero (ha 2)]
  ring

private theorem dirichlet_fin3_eval0_sq {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    ∫ z : EuclideanSpace ℝ (Fin 3), z 0 ^ 2 ∂TauCeti.Probability.dirichletMeasure a =
      a 0 * (a 0 + 1) / ((∑ i, a i) * ((∑ i, a i) + 1)) := by
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hpow : (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0 ^ 2) =
      fun z ↦ ∏ i : Fin 3, z i ^ (![2, 0, 0] : Fin 3 → ℕ) i := by
    funext z; rw [Fin.prod_univ_three]; simp
  have hsumk : ∑ i : Fin 3, ((![2, 0, 0] : Fin 3 → ℕ) i : ℝ) = 2 := by
    rw [Fin.sum_univ_three]; norm_num
  rw [hpow, TauCeti.Probability.integral_prod_pow_dirichletMeasure ha ![2, 0, 0],
    hsumk, Fin.prod_univ_three, gamma_inv_add_two hA]
  change (1 / ((∑ i, a i) * ((∑ i, a i) + 1))) *
      ((Real.Gamma (a 0 + ((2 : ℕ) : ℝ)) / Real.Gamma (a 0)) *
       (Real.Gamma (a 1 + ((0 : ℕ) : ℝ)) / Real.Gamma (a 1)) *
       (Real.Gamma (a 2 + ((0 : ℕ) : ℝ)) / Real.Gamma (a 2))) = _
  rw [Nat.cast_ofNat, gamma_div_add_two (ha 0), gamma_div_add_zero (ha 1),
    gamma_div_add_zero (ha 2)]
  ring

private theorem dirichlet_fin3_eval0_mul_eval2 {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    ∫ z : EuclideanSpace ℝ (Fin 3), z 0 * z 2 ∂TauCeti.Probability.dirichletMeasure a =
      a 0 * a 2 / ((∑ i, a i) * ((∑ i, a i) + 1)) := by
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hpow : (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0 * z 2) =
      fun z ↦ ∏ i : Fin 3, z i ^ (![1, 0, 1] : Fin 3 → ℕ) i := by
    funext z; rw [Fin.prod_univ_three]; simp
  have hsumk : ∑ i : Fin 3, ((![1, 0, 1] : Fin 3 → ℕ) i : ℝ) = 2 := by
    rw [Fin.sum_univ_three]; norm_num
  rw [hpow, TauCeti.Probability.integral_prod_pow_dirichletMeasure ha ![1, 0, 1],
    hsumk, Fin.prod_univ_three, gamma_inv_add_two hA]
  change (1 / ((∑ i, a i) * ((∑ i, a i) + 1))) *
      ((Real.Gamma (a 0 + ((1 : ℕ) : ℝ)) / Real.Gamma (a 0)) *
       (Real.Gamma (a 1 + ((0 : ℕ) : ℝ)) / Real.Gamma (a 1)) *
       (Real.Gamma (a 2 + ((1 : ℕ) : ℝ)) / Real.Gamma (a 2))) = _
  rw [Nat.cast_one, gamma_div_add_one (ha 0), gamma_div_add_zero (ha 1),
    gamma_div_add_one (ha 2)]
  ring

private theorem sum_coordBlock3_param {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    (αInf : ℝ) (k : ℕ) :
    ∑ j : Fin 3, ![α k, remParam α {k}, αInf] j = (∑' i, α i) + αInf := by
  have hadd := remParam_add_sum hα hsum {k}
  rw [Finset.sum_singleton] at hadd
  rw [Fin.sum_univ_three]
  change α k + remParam α {k} + αInf = (∑' i, α i) + αInf
  linarith

private theorem coordBlock3_param_pos {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {αInf : ℝ} (hαInf : 0 < αInf) (k : ℕ) :
    ∀ j : Fin 3, 0 < ![α k, remParam α {k}, αInf] j :=
  fin3Cases (hα k) (remParam_pos hα hsum {k}) hαInf

/-- Exact first absolute moment `∫ |y_k| dμ = α_k / (∑' i, α_i + α_∞)` under
`infiniteDirichletMeasure`. -/
theorem integral_coord_infiniteDirichletMeasure {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) (k : ℕ) :
    ∫ y, |y.coord k| ∂infiniteDirichletMeasure α αInf hα hsum hαInf =
      α k / ((∑' i, α i) + αInf) := by
  have heq : (fun y : InfiniteSimplex ↦ |y.coord k|) =
      fun y ↦ (coordBlock3 k y) 0 := funext fun y ↦ by
    simp [abs_of_nonneg (y.coord_nonneg k)]
  have hm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0)
      ((infiniteDirichletMeasure α αInf hα hsum hαInf).map (coordBlock3 k)) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.aestronglyMeasurable
  rw [heq, ← integral_map (measurable_coordBlock3 k).aemeasurable hm,
    map_coordBlock3_infiniteDirichletMeasure hα hsum hαInf k,
    dirichlet_fin3_eval0 (coordBlock3_param_pos hα hsum hαInf k),
    sum_coordBlock3_param hα hsum αInf k]
  rfl

/-- Exact second moment `∫ y_k^2 dμ = α_k (α_k + 1) / (A (A + 1))` under
`infiniteDirichletMeasure`. -/
theorem integral_coord_sq_infiniteDirichletMeasure {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) (k : ℕ) :
    ∫ y, (y.coord k) ^ 2 ∂infiniteDirichletMeasure α αInf hα hsum hαInf =
      α k * (α k + 1) / (((∑' i, α i) + αInf) * (((∑' i, α i) + αInf) + 1)) := by
  have heq : (fun y : InfiniteSimplex ↦ (y.coord k) ^ 2) =
      fun y ↦ (coordBlock3 k y) 0 ^ 2 := funext fun y ↦ by simp
  have hm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0 ^ 2)
      ((infiniteDirichletMeasure α αInf hα hsum hαInf).map (coordBlock3 k)) :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2).aestronglyMeasurable
  rw [heq, ← integral_map (measurable_coordBlock3 k).aemeasurable hm,
    map_coordBlock3_infiniteDirichletMeasure hα hsum hαInf k,
    dirichlet_fin3_eval0_sq (coordBlock3_param_pos hα hsum hαInf k),
    sum_coordBlock3_param hα hsum αInf k]
  rfl

/-- Exact weighted first-type Dirichlet form evaluation on coordinate functions `y ↦ y_k`. -/
theorem weightedFirstTypeFormInf_coord_eq {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {αInf : ℝ} (hαInf : 0 < αInf) (γ : ℕ → ℝ) (k : ℕ) :
    weightedFirstTypeFormInf α αInf hα hsum hαInf γ (fun y ↦ y.coord k) (fun y ↦ y.coord k) =
      γ k * (α k * αInf) / (((∑' i, α i) + αInf) * (((∑' i, α i) + αInf) + 1)) := by
  have heq : (fun y : InfiniteSimplex ↦ y.coord k * y.oneSubNorm) =
      fun y ↦ (coordBlock3 k y) 0 * (coordBlock3 k y) 2 := funext fun y ↦ by simp
  have hm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0 * z 2)
      ((infiniteDirichletMeasure α αInf hα hsum hαInf).map (coordBlock3 k)) :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.mul
      (EuclideanSpace.proj (2 : Fin 3)).continuous).aestronglyMeasurable
  rw [weightedFirstTypeFormInf_coord, heq,
    ← integral_map (measurable_coordBlock3 k).aemeasurable hm,
    map_coordBlock3_infiniteDirichletMeasure hα hsum hαInf k,
    dirichlet_fin3_eval0_mul_eval2 (coordBlock3_param_pos hα hsum hαInf k),
    sum_coordBlock3_param hα hsum αInf k]
  change γ k * (α k * αInf / (((∑' i, α i) + αInf) * (((∑' i, α i) + αInf) + 1))) = _
  ring

private theorem tailBlock3_param_pos {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {αInf : ℝ} (hαInf : 0 < αInf) (n k : ℕ) :
    ∀ j : Fin 3, 0 < ![(∑ i ∈ range n, α i) + αInf, α k,
      remParam (fun r ↦ α (n + r)) {k - n}] j :=
  fin3Cases
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hα i).le) hαInf)
    (hα k)
    (remParam_pos (fun r ↦ hα (n + r)) (hsum.comp_injective (add_right_injective n)) {k - n})

private theorem sum_tailBlock3_param {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    (αInf : ℝ) {n k : ℕ} (hnk : n ≤ k) :
    ∑ j : Fin 3, ![(∑ i ∈ range n, α i) + αInf, α k,
        remParam (fun r ↦ α (n + r)) {k - n}] j =
      (∑' i, α i) + αInf := by
  have h1 := remParam_add_sum (fun r ↦ hα (n + r))
    (hsum.comp_injective (add_right_injective n)) {k - n}
  rw [Finset.sum_singleton, Nat.add_sub_cancel' hnk] at h1
  have h2 := hsum.sum_add_tsum_nat_add n
  simp_rw [add_comm _ n] at h2
  rw [Fin.sum_univ_three]
  change ((∑ i ∈ range n, α i) + αInf) + α k + remParam (fun r ↦ α (n + r)) {k - n} =
    (∑' i, α i) + αInf
  linarith

private theorem integrable_tailBlock3_integrand {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) (n k : ℕ)
    (hc : 1 < (∑ i ∈ range n, α i) + αInf) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0)⁻¹ * (z 1 * (1 - z 1)))
      (TauCeti.Probability.dirichletMeasure
        ![(∑ i ∈ range n, α i) + αInf, α k, remParam (fun r ↦ α (n + r)) {k - n}]) := by
  let a : Fin 3 → ℝ :=
    ![(∑ i ∈ range n, α i) + αInf, α k, remParam (fun r ↦ α (n + r)) {k - n}]
  let q : Fin 3 → ℝ := ![-1, 1, 1]
  have ha := tailBlock3_param_pos hα hsum hαInf n k
  have hq : ∀ i : Fin 3, 0 < a i + q i := fin3Cases
    (by change 0 < ((∑ i ∈ range n, α i) + αInf) + (-1); linarith)
    (by change 0 < α k + 1; linarith [hα k])
    (by change 0 < a 2 + 1; linarith [ha 2])
  have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1)
      (TauCeti.Probability.dirichletMeasure a) := by
    refine (TauCeti.Probability.integrable_prod_pow_dirichletMeasure a ![0, 1, 0]).congr
      (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [Fin.prod_univ_three]; simp
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0) ^ (-1 : ℝ) * z 1 * z 2)
      (TauCeti.Probability.dirichletMeasure a) := by
    refine (TauCeti.Probability.integrable_prod_rpow_dirichletMeasure (a := a) hq).congr
      (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [Fin.prod_univ_three]
    change z 0 ^ (-1 : ℝ) * z 1 ^ (1 : ℝ) * z 2 ^ (1 : ℝ) = _
    simp [mul_assoc]
  have hae : (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1 + (z 0) ^ (-1 : ℝ) * z 1 * z 2) =ᵐ[
      TauCeti.Probability.dirichletMeasure a]
      fun z ↦ (z 0)⁻¹ * (z 1 * (1 - z 1)) := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a),
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := a)] with z hzpos hzsum
    rw [Fin.sum_univ_three] at hzsum
    have h1z1 : 1 - z 1 = z 0 + z 2 := by linarith
    have hz0ne : z 0 ≠ 0 := (hzpos 0).ne'
    rw [h1z1, Real.rpow_neg_one]
    field_simp
  exact (h1.add h2).congr hae

/-- Integrability of the second-type Dirichlet form integrand for coordinate functions `y ↦ y_k`
when `n ≤ k` and `1 < ∑_{i < n} α_i + α_∞`. -/
theorem integrable_weightedSecondType_coord {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) {n k : ℕ} (hnk : n ≤ k)
    (hc : 1 < (∑ i ∈ range n, α i) + αInf) :
    Integrable (fun y : InfiniteSimplex ↦
        (1 - ∑' r : ℕ, y.coord (n + r))⁻¹ * (y.coord k * (1 - y.coord k)))
      (infiniteDirichletMeasure α αInf hα hsum hαInf) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ (z 0)⁻¹ * (z 1 * (1 - z 1))
  have hg_int := integrable_tailBlock3_integrand hα hsum hαInf n k hc
  rw [← map_tailBlock3_infiniteDirichletMeasure hα hsum hαInf hnk] at hg_int
  have hcomp : g ∘ tailBlock3 n k = fun y : InfiniteSimplex ↦
      (1 - ∑' r : ℕ, y.coord (n + r))⁻¹ * (y.coord k * (1 - y.coord k)) :=
    funext fun y ↦ by simp [g]
  rw [← hcomp]
  exact (integrable_map_measure hg_int.aestronglyMeasurable
    (measurable_tailBlock3 n k).aemeasurable).1 hg_int

/-- Exact weighted second-type Dirichlet form evaluation on coordinate functions `y ↦ y_k` when
`n ≤ k` and `1 < ∑_{i < n} α_i + α_∞`. -/
theorem weightedSecondTypeFormInf_coord_eq {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) {n k : ℕ} (hnk : n ≤ k)
    (hc : 1 < (∑ i ∈ range n, α i) + αInf) (γ : ℕ → ℝ) :
    weightedSecondTypeFormInf α αInf hα hsum hαInf n γ
        (fun y ↦ y.coord k) (fun y ↦ y.coord k) =
      (γ k) ^ 2 * (α k * (((∑' i, α i) + αInf) - α k - 1) /
        (((∑' i, α i) + αInf) * (((∑ i ∈ range n, α i) + αInf) - 1))) := by
  let c : ℝ := (∑ i ∈ range n, α i) + αInf
  let b : ℝ := remParam (fun r ↦ α (n + r)) {k - n}
  let A : ℝ := (∑' i, α i) + αInf
  let a : Fin 3 → ℝ := ![c, α k, b]
  let q : Fin 3 → ℝ := ![-1, 1, 1]
  have ha : ∀ i, 0 < a i := tailBlock3_param_pos hα hsum hαInf n k
  have ha_sum : ∑ i, a i = A := sum_tailBlock3_param hα hsum αInf hnk
  have hA : 0 < A := add_pos_of_nonneg_of_pos (tsum_nonneg fun i ↦ (hα i).le) hαInf
  have hc1 : 0 < c - 1 := sub_pos.2 hc
  have hb : 0 < b := ha 2
  have hq : ∀ i, 0 < a i + q i := fin3Cases
    (by change 0 < c + (-1); linarith)
    (by change 0 < α k + 1; linarith [hα k])
    (by change 0 < b + 1; linarith)
  have h1_int : Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1)
      (TauCeti.Probability.dirichletMeasure a) := by
    refine (TauCeti.Probability.integrable_prod_pow_dirichletMeasure a ![0, 1, 0]).congr
      (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [Fin.prod_univ_three]; simp
  have h2_int : Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0) ^ (-1 : ℝ) * z 1 * z 2)
      (TauCeti.Probability.dirichletMeasure a) := by
    refine (TauCeti.Probability.integrable_prod_rpow_dirichletMeasure (a := a) hq).congr
      (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [Fin.prod_univ_three]
    change z 0 ^ (-1 : ℝ) * z 1 ^ (1 : ℝ) * z 2 ^ (1 : ℝ) = _
    simp [mul_assoc]
  have hae : (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0)⁻¹ * (z 1 * (1 - z 1))) =ᵐ[
      TauCeti.Probability.dirichletMeasure a]
      fun z ↦ z 1 + (z 0) ^ (-1 : ℝ) * z 1 * z 2 := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a),
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := a)] with z hzpos hzsum
    rw [Fin.sum_univ_three] at hzsum
    have h1z1 : 1 - z 1 = z 0 + z 2 := by linarith
    have hz0ne : z 0 ≠ 0 := (hzpos 0).ne'
    rw [h1z1, Real.rpow_neg_one]
    field_simp
  have hI1 : ∫ z : EuclideanSpace ℝ (Fin 3), z 1 ∂TauCeti.Probability.dirichletMeasure a =
      α k / A := by
    rw [dirichlet_fin3_eval1 ha, ha_sum]
    rfl
  have hI2 : ∫ z : EuclideanSpace ℝ (Fin 3), (z 0) ^ (-1 : ℝ) * z 1 * z 2
      ∂TauCeti.Probability.dirichletMeasure a = α k * b / (A * (c - 1)) := by
    have hprod_eq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0) ^ (-1 : ℝ) * z 1 * z 2) =
        fun z ↦ ∏ i : Fin 3, z i ^ q i := by
      funext z; rw [Fin.prod_univ_three]
      change _ = z 0 ^ (-1 : ℝ) * z 1 ^ (1 : ℝ) * z 2 ^ (1 : ℝ)
      simp [mul_assoc]
    rw [hprod_eq, TauCeti.Probability.integral_prod_rpow_dirichletMeasure ha hq,
      ha_sum, Fin.prod_univ_three]
    have hqsum : ∑ i : Fin 3, q i = 1 := by rw [Fin.sum_univ_three]; norm_num [q]
    have h0 : Real.Gamma (a 0 + q 0) / Real.Gamma (a 0) = 1 / (c - 1) := by
      have hGc : Real.Gamma c = (c - 1) * Real.Gamma (c - 1) := by
        simpa only [sub_add_cancel] using Real.Gamma_add_one hc1.ne'
      have hGc1 : Real.Gamma (c - 1) ≠ 0 := (Real.Gamma_pos_of_pos hc1).ne'
      rw [show a 0 + q 0 = c - 1 by simp [a, q]; ring, show a 0 = c from rfl, hGc]
      field_simp
    have h1 : Real.Gamma (a 1 + q 1) / Real.Gamma (a 1) = α k := by
      change Real.Gamma (α k + 1) / Real.Gamma (α k) = α k
      exact gamma_div_add_one (hα k)
    have h2 : Real.Gamma (a 2 + q 2) / Real.Gamma (a 2) = b := by
      change Real.Gamma (b + 1) / Real.Gamma b = b
      exact gamma_div_add_one hb
    rw [hqsum, gamma_inv_add_one hA, h0, h1, h2]
    field_simp [hA.ne', hc1.ne']
  have hcomp : (fun y : InfiniteSimplex ↦
      (1 - ∑' r : ℕ, y.coord (n + r))⁻¹ * (y.coord k * (1 - y.coord k))) =
      fun y ↦ ((tailBlock3 n k y) 0)⁻¹ * ((tailBlock3 n k y) 1 * (1 - (tailBlock3 n k y) 1)) :=
    funext fun y ↦ by simp
  have hm : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0)⁻¹ * (z 1 * (1 - z 1)))
      ((infiniteDirichletMeasure α αInf hα hsum hαInf).map (tailBlock3 n k)) :=
    (((EuclideanSpace.proj (0 : Fin 3)).continuous.measurable.inv).mul
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.measurable.mul
        (measurable_const.sub
          (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable))).aestronglyMeasurable
  rw [weightedSecondTypeFormInf_coord, hcomp,
    ← integral_map (measurable_tailBlock3 n k).aemeasurable hm,
    map_tailBlock3_infiniteDirichletMeasure hα hsum hαInf hnk,
    integral_congr_ae hae, integral_add h1_int h2_int, hI1, hI2]
  have hsum3 : c + α k + b = A := by
    rw [Fin.sum_univ_three] at ha_sum
    exact ha_sum
  have hb_eq : b = A - α k - c := by linarith
  have hfrac : α k / A + α k * b / (A * (c - 1)) = α k * (A - α k - 1) / (A * (c - 1)) := by
    rw [hb_eq]
    field_simp [hA.ne', hc1.ne']
    ring
  rw [hfrac]

/-! ### Concrete parameter witnesses and standing-hypothesis non-vacuity -/

/-- Dyadic summable parameter sequence `α_i = 2^{-(i + 1)}`. -/
def witnessAlpha (i : ℕ) : ℝ := (2 : ℝ) ^ (-(i + 1 : ℤ))

theorem witnessAlpha_def (i : ℕ) : witnessAlpha i = (2 : ℝ) ^ (-(i + 1 : ℤ)) := by
  simp only [witnessAlpha]

private theorem witnessAlpha_eq_pow (i : ℕ) : witnessAlpha i = (1 / 2 : ℝ) ^ (i + 1) := by
  rw [witnessAlpha_def, show -(i + 1 : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, ← inv_pow, one_div]

theorem witnessAlpha_pos (i : ℕ) : 0 < witnessAlpha i := by
  rw [witnessAlpha_eq_pow]
  positivity

theorem witnessAlpha_summable : Summable witnessAlpha := by
  have heq : witnessAlpha = fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := by
    funext i
    rw [witnessAlpha_eq_pow, pow_succ']
  rw [heq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)

theorem tsum_witnessAlpha : ∑' i, witnessAlpha i = 1 := by
  have heq : witnessAlpha = fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := by
    funext i
    rw [witnessAlpha_eq_pow, pow_succ']
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem sum_range_witnessAlpha (n : ℕ) :
    ∑ i ∈ range n, witnessAlpha i = 1 - (2 : ℝ) ^ (-(n : ℤ)) := by
  have h1 : ∑ i ∈ range n, witnessAlpha i = (1 / 2 : ℝ) * ∑ i ∈ range n, (1 / 2 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [witnessAlpha_eq_pow, pow_succ']
  rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
  ring

/-- Constant weight sequence `γ_i = 1`. -/
def witnessGammaOne (_ : ℕ) : ℝ := 1

theorem witnessGammaOne_def (i : ℕ) : witnessGammaOne i = 1 := by
  simp only [witnessGammaOne]

/-- Unbounded increasing weight sequence `γ_i = i + 1`. -/
def witnessGammaGrow (i : ℕ) : ℝ := (i : ℝ) + 1

theorem witnessGammaGrow_def (i : ℕ) : witnessGammaGrow i = (i : ℝ) + 1 := by
  simp only [witnessGammaGrow]

private theorem ciInf_witnessGammaOne (n : ℕ) :
    (⨅ k : ℕ, witnessGammaOne (n + k)) = 1 := by
  simp only [witnessGammaOne_def]
  exact ciInf_const

private theorem ciInf_witnessGammaGrow (n : ℕ) :
    (⨅ k : ℕ, witnessGammaGrow (n + k)) = (n : ℝ) + 1 := by
  have hge : ∀ k : ℕ, (n : ℝ) + 1 ≤ witnessGammaGrow (n + k) := fun k ↦ by
    rw [witnessGammaGrow_def]
    push_cast
    linarith
  have hbdd : BddBelow (Set.range fun k : ℕ ↦ witnessGammaGrow (n + k)) :=
    ⟨(n : ℝ) + 1, Set.forall_mem_range.2 hge⟩
  refine le_antisymm ?_ (le_ciInf hge)
  exact (ciInf_le hbdd 0).trans_eq (by simp [witnessGammaGrow_def])

/-! ### Threshold predicates and formal disproofs of Theorems 3.1 and 4.1 -/

/-- Threshold condition determining `n` for the weighted first-type super-Poincaré
inequality. -/
def thm3ThresholdCond (α : ℕ → ℝ) (αInf : ℝ) (γ : ℕ → ℝ) (r : ℝ) (n : ℕ) : Prop :=
  1 / (((∑ i ∈ range n, α i) + αInf) * ⨅ k : ℕ, γ (n + k)) ≤ r

theorem thm3ThresholdCond_iff (α : ℕ → ℝ) (αInf : ℝ) (γ : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    thm3ThresholdCond α αInf γ r n ↔
      1 / (((∑ i ∈ range n, α i) + αInf) * ⨅ k : ℕ, γ (n + k)) ≤ r := by
  simp only [thm3ThresholdCond]

/-- Decay exponent `∑_{i < n} max 1 (2 α_i) + max (α_∞ - 1) 0` for the weighted first-type
super-Poincaré inequality. -/
def thm3Exponent (α : ℕ → ℝ) (αInf : ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range n, max (1 : ℝ) (2 * α i)) + max (αInf - 1) 0

theorem thm3Exponent_def (α : ℕ → ℝ) (αInf : ℝ) (n : ℕ) :
    thm3Exponent α αInf n = (∑ i ∈ range n, max (1 : ℝ) (2 * α i)) + max (αInf - 1) 0 := by
  simp only [thm3Exponent]

private theorem thm3_witness_one_minimal :
    thm3ThresholdCond witnessAlpha (1 / 4) witnessGammaOne 1 2 ∧
      ∀ m, thm3ThresholdCond witnessAlpha (1 / 4) witnessGammaOne 1 m → 2 ≤ m := by
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [thm3ThresholdCond_iff, sum_range_witnessAlpha, ciInf_witnessGammaOne]
    norm_num
  · rw [thm3ThresholdCond_iff, sum_range_witnessAlpha, ciInf_witnessGammaOne, mul_one] at hm
    by_contra! hm2
    interval_cases m <;> norm_num at hm

/-- Joint non-vacuity of the standing hypotheses and minimal first-type threshold indices for
`witnessGammaOne` (`αInf = 1 / 4`, `r = 1`, `n = 2`) and `witnessGammaGrow`
(`αInf = 2`, `r ≥ 1`, `n = 1`). -/
theorem standingHypotheses_nonempty_thm3_1 :
    (∀ i, 0 < witnessAlpha i) ∧ Summable witnessAlpha ∧ (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 2 ∧
      (∀ i, 1 ≤ witnessGammaOne i) ∧ (∀ i, 1 ≤ witnessGammaGrow i) ∧
      (1 ≤ 2 ∧ thm3ThresholdCond witnessAlpha (1 / 4) witnessGammaOne 1 2 ∧
        ∀ m, thm3ThresholdCond witnessAlpha (1 / 4) witnessGammaOne 1 m → 2 ≤ m) ∧
      (∀ r : ℝ, 1 ≤ r → (1 : ℕ) ≤ 1 ∧ thm3ThresholdCond witnessAlpha 2 witnessGammaGrow r 1 ∧
        ∀ m, 1 ≤ m → thm3ThresholdCond witnessAlpha 2 witnessGammaGrow r m → 1 ≤ m) := by
  refine ⟨witnessAlpha_pos, witnessAlpha_summable, by norm_num, by norm_num, fun _ ↦ le_rfl,
    fun i ↦ by rw [witnessGammaGrow_def]; linarith, ⟨by norm_num, thm3_witness_one_minimal⟩,
    fun r hr ↦ ⟨le_rfl, ?_, fun _ hm _ ↦ hm⟩⟩
  rw [thm3ThresholdCond_iff, sum_range_witnessAlpha, ciInf_witnessGammaGrow]
  norm_num
  linarith

/-- Disproof of the weighted first-type super-Poincaré inequality at fixed `r = 1` for `γ ≡ 1`
and any function `β : ℝ → ℝ`, tested along the coordinate family `f_k(y) = y_k`. -/
theorem thm3_1_disproof_fixed_r_any_beta :
    1 ≤ 2 ∧ thm3ThresholdCond witnessAlpha (1 / 4) witnessGammaOne 1 2 ∧
      (∀ m, thm3ThresholdCond witnessAlpha (1 / 4) witnessGammaOne 1 m → 2 ≤ m) ∧
      ∀ β : ℝ → ℝ, ¬ (∀ f : InfiniteSimplex → ℝ, IsCylindricalC 1 f →
        ∫ y, f y ^ 2 ∂infiniteDirichletMeasure witnessAlpha (1 / 4) witnessAlpha_pos
            witnessAlpha_summable (by norm_num) ≤
          1 * weightedFirstTypeFormInf witnessAlpha (1 / 4) witnessAlpha_pos
            witnessAlpha_summable (by norm_num) witnessGammaOne f f +
          β 1 * (∫ y, |f y| ∂infiniteDirichletMeasure witnessAlpha (1 / 4) witnessAlpha_pos
            witnessAlpha_summable (by norm_num)) ^ 2) := by
  refine ⟨by norm_num, thm3_witness_one_minimal.1, thm3_witness_one_minimal.2, fun β hβ ↦ ?_⟩
  have hA : (∑' i, witnessAlpha i) + (1 / 4 : ℝ) = 5 / 4 := by
    rw [tsum_witnessAlpha]
    norm_num
  have hbound (k : ℕ) : (5 / 12 : ℝ) ≤ β 1 * witnessAlpha k := by
    have hk := hβ (fun y ↦ y.coord k) (isCylindricalC_coord 1 k)
    rw [integral_coord_sq_infiniteDirichletMeasure, weightedFirstTypeFormInf_coord_eq,
      integral_coord_infiniteDirichletMeasure, hA, witnessGammaOne_def] at hk
    have hak : 0 < witnessAlpha k := witnessAlpha_pos k
    have hdiff_eq : witnessAlpha k * (witnessAlpha k + 1) / ((5 / 4 : ℝ) * (5 / 4 + 1)) -
        1 * (1 * (witnessAlpha k * (1 / 4)) / ((5 / 4 : ℝ) * (5 / 4 + 1))) =
        (4 / 15 : ℝ) * witnessAlpha k + (16 / 45 : ℝ) * witnessAlpha k ^ 2 := by ring
    have hrhs_eq : β 1 * (witnessAlpha k / (5 / 4 : ℝ)) ^ 2 =
        (16 / 25 : ℝ) * (β 1 * witnessAlpha k ^ 2) := by ring
    have hquad : (4 / 15 : ℝ) * witnessAlpha k ≤
        (16 / 25 : ℝ) * (β 1 * witnessAlpha k ^ 2) := by
      have hsq : 0 ≤ (16 / 45 : ℝ) * witnessAlpha k ^ 2 := by positivity
      linarith
    have hmul : witnessAlpha k * (5 / 12 : ℝ) ≤ witnessAlpha k * (β 1 * witnessAlpha k) := by
      linarith
    exact (mul_le_mul_iff_right₀ hak).1 hmul
  have htend : ∃ k : ℕ, |β 1| * witnessAlpha k < 5 / 12 := by
    let B : ℝ := max |β 1| 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 5 / 12) hB)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k, ?_⟩
    have hle1 : |β 1| * witnessAlpha k ≤ B * (1 / 2 : ℝ) ^ k := by
      rw [witnessAlpha_eq_pow, pow_succ']
      refine mul_le_mul (le_max_left _ _) ?_ (by positivity) hB.le
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    exact hle1.trans_lt ((lt_div_iff₀' hB).1 hk)
  obtain ⟨k, hk⟩ := htend
  have h1 := hbound k
  have h2 : β 1 * witnessAlpha k ≤ |β 1| * witnessAlpha k :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (witnessAlpha_pos k).le
  linarith

/-- For `γ ≡ 1` and `αInf = 1 / 4`, the first-type threshold condition is uninhabited for
`r = 1 / 2`. -/
theorem thm3_1_threshold_uninhabited_small_r :
    ¬ ∃ n : ℕ, thm3ThresholdCond witnessAlpha (1 / 4) witnessGammaOne (1 / 2) n := by
  rintro ⟨n, hn⟩
  rw [thm3ThresholdCond_iff, sum_range_witnessAlpha, ciInf_witnessGammaOne, mul_one] at hn
  have hpos : 0 < 1 - (2 : ℝ) ^ (-(n : ℤ)) + 1 / 4 := by
    have hle : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast, inv_le_one_iff₀]
      right
      exact one_le_pow₀ (by norm_num)
    linarith
  have hle : 1 - (2 : ℝ) ^ (-(n : ℤ)) + 1 / 4 ≤ 5 / 4 := by
    have hzp : 0 < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    linarith
  have hinv := (one_div_le hpos (by norm_num : (0 : ℝ) < 1 / 2)).1 hn
  linarith

private theorem exp_decay_refutes_const_one {a c₀ κ r : ℝ} (ha : 0 < a) (hr : a ≤ r)
    (hκ : 1 ≤ κ) (hrc : a * (max c₀ 0 + 1) ≤ r) (hbound : 1 ≤ c₀ * (r / a) ^ (-κ)) : False := by
  have hra : 1 ≤ r / a := (one_le_div ha).2 hr
  have hrpow : r / a ≤ (r / a) ^ κ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hra hκ
  have hinv : (r / a) ^ (-κ) ≤ a / r := by
    rw [Real.rpow_neg (by positivity)]
    have hinv' := inv_anti₀ (by positivity : 0 < r / a) hrpow
    rwa [inv_div] at hinv'
  have hc0 : 0 ≤ max c₀ 0 := le_max_right _ _
  have hrpos : 0 < r := lt_of_lt_of_le ha hr
  have hstep1 : c₀ * (r / a) ^ (-κ) ≤ max c₀ 0 * (a / r) :=
    mul_le_mul (le_max_left _ _) hinv (by positivity) hc0
  have hstep2 : max c₀ 0 * (a / r) ≤ max c₀ 0 / (max c₀ 0 + 1) := by
    have hdiv : a / r ≤ 1 / (max c₀ 0 + 1) := by
      rw [div_le_div_iff₀ hrpos (by positivity)]
      linarith
    calc max c₀ 0 * (a / r) ≤ max c₀ 0 * (1 / (max c₀ 0 + 1)) :=
          mul_le_mul_of_nonneg_left hdiv hc0
      _ = max c₀ 0 / (max c₀ 0 + 1) := by ring
  have hlt : max c₀ 0 / (max c₀ 0 + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

/-- Refutation of the weighted first-type super-Poincaré claim even for the unbounded weight
sequence `γ_i = i + 1`, proved by testing constant `f ≡ 1` as `r → ∞`. -/
theorem theorem_3_1_weight_disproof_unbounded_gamma :
    ¬ (∃ β : ℝ → ℝ, ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧
        ∀ r > 0, ∀ n,
          (1 ≤ n → thm3ThresholdCond witnessAlpha 2 witnessGammaGrow r n →
            (∀ m, 1 ≤ m → thm3ThresholdCond witnessAlpha 2 witnessGammaGrow r m → n ≤ m) →
            (∀ f : InfiniteSimplex → ℝ, IsCylindricalC 1 f →
              ∫ y, f y ^ 2 ∂infiniteDirichletMeasure witnessAlpha 2 witnessAlpha_pos
                  witnessAlpha_summable (by norm_num) ≤
                r * weightedFirstTypeFormInf witnessAlpha 2 witnessAlpha_pos
                  witnessAlpha_summable (by norm_num) witnessGammaGrow f f +
                β r * (∫ y, |f y| ∂infiniteDirichletMeasure witnessAlpha 2 witnessAlpha_pos
                  witnessAlpha_summable (by norm_num)) ^ 2) ∧
            β r ≤ c n * (r / 3) ^ (-thm3Exponent witnessAlpha 2 n))) := by
  rintro ⟨β, c, _, h⟩
  let r : ℝ := max 3 (3 * (max (c 1) 0 + 1))
  have hr3 : 3 ≤ r := le_max_left _ _
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr3
  have hthr : thm3ThresholdCond witnessAlpha 2 witnessGammaGrow r 1 := by
    rw [thm3ThresholdCond_iff, sum_range_witnessAlpha, ciInf_witnessGammaGrow]
    norm_num
    linarith
  have hsp := h r hr_pos 1 le_rfl hthr (fun _ hm _ ↦ hm)
  have hf1 := hsp.1 (fun _ ↦ 1) (isCylindricalC_const 1 1)
  have hμ := isProbabilityMeasure_infiniteDirichletMeasure witnessAlpha 2 witnessAlpha_pos
    witnessAlpha_summable (by norm_num : (0 : ℝ) < 2)
  simp only [one_pow, integral_const, probReal_univ, one_smul,
    weightedFirstTypeFormInf_const_left, mul_zero, abs_one, mul_one, zero_add] at hf1
  have hκ : 1 ≤ thm3Exponent witnessAlpha 2 1 := by
    rw [thm3Exponent_def, Finset.sum_range_one]
    have hmax : (1 : ℝ) ≤ max 1 (2 * witnessAlpha 0) := le_max_left _ _
    have hmax2 : (0 : ℝ) ≤ max ((2 : ℝ) - 1) 0 := le_max_right _ _
    linarith
  exact exp_decay_refutes_const_one (a := 3) (c₀ := c 1) (κ := thm3Exponent witnessAlpha 2 1)
    (r := r) (by norm_num) hr3 hκ (le_max_right _ _) (hf1.trans hsp.2)

/-- Refutation of the universally quantified weighted first-type super-Poincaré claim across all
parameter triples `(α, α_∞, γ)`. -/
theorem theorem_3_1_weight_disproof :
    ¬ (∀ (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i) (hsum : Summable α) (hαInf : 0 < αInf)
        (γ : ℕ → ℝ), (∀ i, 1 ≤ γ i) →
        ∃ β : ℝ → ℝ, ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧
          ∀ r > 0, ∀ n,
            (1 ≤ n → thm3ThresholdCond α αInf γ r n →
              (∀ m, 1 ≤ m → thm3ThresholdCond α αInf γ r m → n ≤ m) →
              (∀ f : InfiniteSimplex → ℝ, IsCylindricalC 1 f →
                ∫ y, f y ^ 2 ∂infiniteDirichletMeasure α αInf hα hsum hαInf ≤
                  r * weightedFirstTypeFormInf α αInf hα hsum hαInf γ f f +
                  β r * (∫ y, |f y| ∂infiniteDirichletMeasure α αInf hα hsum hαInf) ^ 2) ∧
              β r ≤ c n * (r / 3) ^ (-thm3Exponent α αInf n))) := by
  intro hall
  exact theorem_3_1_weight_disproof_unbounded_gamma
    (hall witnessAlpha 2 witnessAlpha_pos witnessAlpha_summable (by norm_num)
      witnessGammaGrow fun i ↦ by rw [witnessGammaGrow_def]; linarith)

/-- Companion refutation of the global `SatisfiesSuperPoincare` formulation of Theorem 3.1,
derived directly from `theorem_3_1_weight_disproof`. -/
theorem theorem_3_1_weight_disproof_superPoincare :
    ¬ (∀ (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i) (hsum : Summable α) (hαInf : 0 < αInf)
        (γ : ℕ → ℝ), (∀ i, 1 ≤ γ i) →
        ∃ β : ℝ → ℝ, ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧
          ProbabilityTheory.SatisfiesSuperPoincare
            (infiniteDirichletMeasure α αInf hα hsum hαInf)
            (weightedFirstTypeFormInf α αInf hα hsum hαInf γ)
            {f | IsCylindricalC 1 f} (fun _ ↦ 1) β ∧
          ∀ r > 0, ∀ n,
            (1 ≤ n → thm3ThresholdCond α αInf γ r n →
              (∀ m, 1 ≤ m → thm3ThresholdCond α αInf γ r m → n ≤ m) →
              β r ≤ c n * (r / 3) ^ (-thm3Exponent α αInf n))) := by
  intro hall
  refine theorem_3_1_weight_disproof fun α αInf hα hsum hαInf γ hγ ↦ ?_
  obtain ⟨β, c, hc, hsp, hbd⟩ := hall α αInf hα hsum hαInf γ hγ
  refine ⟨β, c, hc, fun r hr n hn1 hthr hmin ↦ ⟨fun f hf ↦ ?_, hbd r hr n hn1 hthr hmin⟩⟩
  simpa only [mul_one] using hsp r hr f (Set.mem_ofPred_eq.mpr hf)

/-- Literal threshold condition for the weighted second-type super-Poincaré inequality, using
`inf_{k ≥ 1} γ_k`. -/
def thm4ThresholdCondLiteral (α : ℕ → ℝ) (αInf : ℝ) (γ : ℕ → ℝ) (r : ℝ) (n : ℕ) : Prop :=
  1 / (((∑ i ∈ range n, α i) + αInf) * ⨅ k : ℕ, γ (1 + k)) ≤ r

theorem thm4ThresholdCondLiteral_iff (α : ℕ → ℝ) (αInf : ℝ) (γ : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    thm4ThresholdCondLiteral α αInf γ r n ↔
      1 / (((∑ i ∈ range n, α i) + αInf) * ⨅ k : ℕ, γ (1 + k)) ≤ r := by
  simp only [thm4ThresholdCondLiteral]

/-- Proof-variant threshold condition for the weighted second-type super-Poincaré inequality,
using `inf_{k ≥ n} γ_k`. -/
def thm4ThresholdCondProof (α : ℕ → ℝ) (αInf : ℝ) (γ : ℕ → ℝ) (r : ℝ) (n : ℕ) : Prop :=
  1 / (((∑ i ∈ range n, α i) + αInf) * ⨅ k : ℕ, γ (n + k)) ≤ r

theorem thm4ThresholdCondProof_iff (α : ℕ → ℝ) (αInf : ℝ) (γ : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    thm4ThresholdCondProof α αInf γ r n ↔
      1 / (((∑ i ∈ range n, α i) + αInf) * ⨅ k : ℕ, γ (n + k)) ≤ r := by
  simp only [thm4ThresholdCondProof]

/-- Decay exponent `∑_{i < n} max 1 (2 α_i) + max (α_∞ - 1) 0` for the weighted second-type
super-Poincaré inequality. -/
def thm4Exponent (α : ℕ → ℝ) (αInf : ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range n, max (1 : ℝ) (2 * α i)) + max (αInf - 1) 0

theorem thm4Exponent_def (α : ℕ → ℝ) (αInf : ℝ) (n : ℕ) :
    thm4Exponent α αInf n = (∑ i ∈ range n, max (1 : ℝ) (2 * α i)) + max (αInf - 1) 0 := by
  simp only [thm4Exponent]

/-- Joint non-vacuity of the standing hypotheses, `1 < ∑_{i < 1} α_i + α_∞`, and minimal
second-type threshold index `n = 1` for `witnessGammaOne` (`r = 1`) and `witnessGammaGrow`
(`r ≥ 1`) under both threshold variants. -/
theorem standingHypotheses_nonempty_thm4_1 :
    (∀ i, 0 < witnessAlpha i) ∧ Summable witnessAlpha ∧ (0 : ℝ) < 2 ∧
      (∀ i, 1 ≤ witnessGammaOne i) ∧ (∀ i, 1 ≤ witnessGammaGrow i) ∧
      1 < (∑ i ∈ range 1, witnessAlpha i) + 2 ∧
      (∃ n, 1 ≤ n ∧ thm4ThresholdCondLiteral witnessAlpha 2 witnessGammaOne 1 n ∧
        ∀ m, 1 ≤ m → thm4ThresholdCondLiteral witnessAlpha 2 witnessGammaOne 1 m → n ≤ m) ∧
      (∃ n, 1 ≤ n ∧ thm4ThresholdCondProof witnessAlpha 2 witnessGammaOne 1 n ∧
        ∀ m, 1 ≤ m → thm4ThresholdCondProof witnessAlpha 2 witnessGammaOne 1 m → n ≤ m) ∧
      (∀ r : ℝ, 1 ≤ r → (1 : ℕ) ≤ 1 ∧
        thm4ThresholdCondLiteral witnessAlpha 2 witnessGammaGrow r 1 ∧
        ∀ m, 1 ≤ m → thm4ThresholdCondLiteral witnessAlpha 2 witnessGammaGrow r m → 1 ≤ m) ∧
      (∀ r : ℝ, 1 ≤ r → (1 : ℕ) ≤ 1 ∧
        thm4ThresholdCondProof witnessAlpha 2 witnessGammaGrow r 1 ∧
        ∀ m, 1 ≤ m → thm4ThresholdCondProof witnessAlpha 2 witnessGammaGrow r m → 1 ≤ m) := by
  refine ⟨witnessAlpha_pos, witnessAlpha_summable, by norm_num, fun _ ↦ le_rfl,
    fun i ↦ by rw [witnessGammaGrow_def]; linarith, ?_, ⟨1, le_rfl, ?_, fun _ hm _ ↦ hm⟩,
    ⟨1, le_rfl, ?_, fun _ hm _ ↦ hm⟩, fun r hr ↦ ⟨le_rfl, ?_, fun _ hm _ ↦ hm⟩,
    fun r hr ↦ ⟨le_rfl, ?_, fun _ hm _ ↦ hm⟩⟩
  · rw [sum_range_witnessAlpha]
    norm_num
  · rw [thm4ThresholdCondLiteral_iff, sum_range_witnessAlpha, ciInf_witnessGammaOne]
    norm_num
  · rw [thm4ThresholdCondProof_iff, sum_range_witnessAlpha, ciInf_witnessGammaOne]
    norm_num
  · rw [thm4ThresholdCondLiteral_iff, sum_range_witnessAlpha, ciInf_witnessGammaGrow]
    norm_num
    linarith
  · rw [thm4ThresholdCondProof_iff, sum_range_witnessAlpha, ciInf_witnessGammaGrow]
    norm_num
    linarith

/-- Disproof of the weighted second-type super-Poincaré inequality at fixed `r = 1 / 8`, `n = 1`
for `γ ≡ 1` and any function `β : ℝ → ℝ`, tested along `f_k(y) = y_k` (`k ≥ 1`). -/
theorem thm4_1_disproof_small_r_any_beta :
    ¬ ∃ β : ℝ → ℝ, ∀ f : InfiniteSimplex → ℝ, IsCylindricalC 1 f →
      ∫ y, f y ^ 2 ∂infiniteDirichletMeasure witnessAlpha 2 witnessAlpha_pos
          witnessAlpha_summable (by norm_num) ≤
        (1 / 8 : ℝ) * weightedSecondTypeFormInf witnessAlpha 2 witnessAlpha_pos
          witnessAlpha_summable (by norm_num) 1 witnessGammaOne f f +
        β (1 / 8) * (∫ y, |f y| ∂infiniteDirichletMeasure witnessAlpha 2 witnessAlpha_pos
          witnessAlpha_summable (by norm_num)) ^ 2 := by
  rintro ⟨β, hβ⟩
  have hA : (∑' i, witnessAlpha i) + (2 : ℝ) = 3 := by
    rw [tsum_witnessAlpha]
    norm_num
  have hc : 1 < (∑ i ∈ range 1, witnessAlpha i) + (2 : ℝ) := by
    rw [sum_range_witnessAlpha]
    norm_num
  have hc_val : (∑ i ∈ range 1, witnessAlpha i) + (2 : ℝ) = 5 / 2 := by
    rw [sum_range_witnessAlpha]
    norm_num
  have hbound (k : ℕ) (hk1 : 1 ≤ k) : (1 / 4 : ℝ) ≤ β (1 / 8) * witnessAlpha k := by
    have hk := hβ (fun y ↦ y.coord k) (isCylindricalC_coord 1 k)
    rw [integral_coord_sq_infiniteDirichletMeasure,
      weightedSecondTypeFormInf_coord_eq witnessAlpha_pos witnessAlpha_summable
        (by norm_num) hk1 hc witnessGammaOne,
      integral_coord_infiniteDirichletMeasure, hA, hc_val, witnessGammaOne_def] at hk
    have hak : 0 < witnessAlpha k := witnessAlpha_pos k
    have hlhs : witnessAlpha k / 12 ≤ witnessAlpha k * (witnessAlpha k + 1) / (3 * (3 + 1)) := by
      have hsub : witnessAlpha k * (witnessAlpha k + 1) / (3 * (3 + 1)) =
          witnessAlpha k / 12 + witnessAlpha k ^ 2 / 12 := by ring
      rw [hsub]
      linarith [sq_nonneg (witnessAlpha k)]
    have hrhs : (1 / 8 : ℝ) * (1 ^ 2 * (witnessAlpha k * (3 - witnessAlpha k - 1) /
        (3 * (5 / 2 - 1)))) ≤ witnessAlpha k / 18 := by
      have heq : (1 / 8 : ℝ) * (1 ^ 2 * (witnessAlpha k * (3 - witnessAlpha k - 1) /
          (3 * (5 / 2 - 1)))) = witnessAlpha k / 18 - witnessAlpha k ^ 2 / 36 := by ring
      rw [heq]
      linarith [sq_nonneg (witnessAlpha k)]
    have hquad : witnessAlpha k / 36 ≤ β (1 / 8) * (witnessAlpha k / 3) ^ 2 := by linarith
    have hmul : witnessAlpha k * (1 / 4 : ℝ) ≤ witnessAlpha k * (β (1 / 8) * witnessAlpha k) := by
      linarith
    exact (mul_le_mul_iff_right₀ hak).1 hmul
  have htend : ∃ k : ℕ, 1 ≤ k ∧ |β (1 / 8)| * witnessAlpha k < 1 / 4 := by
    let B : ℝ := max |β (1 / 8)| 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hB)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k + 1, by omega, ?_⟩
    have hle1 : |β (1 / 8)| * witnessAlpha (k + 1) ≤ B * (1 / 2 : ℝ) ^ k := by
      rw [witnessAlpha_eq_pow]
      refine mul_le_mul (le_max_left _ _) ?_ (by positivity) hB.le
      calc (1 / 2 : ℝ) ^ (k + 1 + 1) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
        _ ≤ 1 * (1 / 2 : ℝ) ^ k := by
          gcongr
          norm_num
        _ = (1 / 2 : ℝ) ^ k := one_mul _
    exact hle1.trans_lt ((lt_div_iff₀' hB).1 hk)
  obtain ⟨k, hk1, hk⟩ := htend
  have h1 := hbound k hk1
  have h2 : β (1 / 8) * witnessAlpha k ≤ |β (1 / 8)| * witnessAlpha k :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (witnessAlpha_pos k).le
  linarith

/-- For `γ ≡ 1` and `αInf = 2`, both second-type threshold conditions are uninhabited for
`r = 1 / 6`. -/
theorem thm4_1_threshold_uninhabited_small_r :
    (¬ ∃ n : ℕ, thm4ThresholdCondLiteral witnessAlpha 2 witnessGammaOne (1 / 6) n) ∧
    (¬ ∃ n : ℕ, thm4ThresholdCondProof witnessAlpha 2 witnessGammaOne (1 / 6) n) := by
  have no_thr (f : ℕ → ℝ) (hf : ∀ n, f n = 1) :
      ¬ ∃ n : ℕ, 1 / (((∑ i ∈ range n, witnessAlpha i) + 2) * f n) ≤ (1 / 6 : ℝ) := by
    rintro ⟨n, hn⟩
    rw [hf n, mul_one, sum_range_witnessAlpha] at hn
    have hzp_pos : 0 < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    have hzp_le : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast, inv_le_one_iff₀]
      right
      exact one_le_pow₀ (by norm_num)
    have hpos : 0 < 1 - (2 : ℝ) ^ (-(n : ℤ)) + 2 := by linarith
    have hinv := (one_div_le hpos (by norm_num : (0 : ℝ) < 1 / 6)).1 hn
    linarith
  exact ⟨no_thr (fun _ ↦ ⨅ k : ℕ, witnessGammaOne (1 + k)) (fun _ ↦ ciInf_witnessGammaOne 1),
    no_thr (fun n ↦ ⨅ k : ℕ, witnessGammaOne (n + k)) ciInf_witnessGammaOne⟩

private theorem thm4_witness_unbounded_refute (thr : ℕ → ℝ → Prop)
    (hthr1 : ∀ r ≥ (1 : ℝ), thr 1 r)
    (h : ∃ β : ℝ → ℝ, ∃ c : ℕ → ℝ, ∀ r > 0, ∀ n,
        (1 ≤ n → thr n r → (∀ m, 1 ≤ m → thr m r → n ≤ m) →
          (∀ f : InfiniteSimplex → ℝ, IsCylindricalC 1 f →
            ∫ y, f y ^ 2 ∂infiniteDirichletMeasure witnessAlpha 2 witnessAlpha_pos
                witnessAlpha_summable (by norm_num) ≤
              r * weightedSecondTypeFormInf witnessAlpha 2 witnessAlpha_pos
                witnessAlpha_summable (by norm_num) n witnessGammaGrow f f +
              β r * (∫ y, |f y| ∂infiniteDirichletMeasure witnessAlpha 2 witnessAlpha_pos
                witnessAlpha_summable (by norm_num)) ^ 2) ∧
          β r ≤ c n * (r / 2) ^ (-thm4Exponent witnessAlpha 2 n))) : False := by
  rcases h with ⟨β, c, h⟩
  let r : ℝ := max 2 (2 * (max (c 1) 0 + 1))
  have hr2 : 2 ≤ r := le_max_left _ _
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr2
  have hsp := h r hr_pos 1 le_rfl (hthr1 r (by linarith)) (fun _ hm _ ↦ hm)
  have hf1 := hsp.1 (fun _ ↦ 1) (isCylindricalC_const 1 1)
  have hμ := isProbabilityMeasure_infiniteDirichletMeasure witnessAlpha 2 witnessAlpha_pos
    witnessAlpha_summable (by norm_num : (0 : ℝ) < 2)
  simp only [one_pow, integral_const, probReal_univ, one_smul,
    weightedSecondTypeFormInf_const_left, mul_zero, abs_one, mul_one, zero_add] at hf1
  have hκ : 1 ≤ thm4Exponent witnessAlpha 2 1 := by
    rw [thm4Exponent_def, Finset.sum_range_one]
    have hmax : (1 : ℝ) ≤ max 1 (2 * witnessAlpha 0) := le_max_left _ _
    have hmax2 : (0 : ℝ) ≤ max ((2 : ℝ) - 1) 0 := le_max_right _ _
    linarith
  exact exp_decay_refutes_const_one (a := 2) (c₀ := c 1) (κ := thm4Exponent witnessAlpha 2 1)
    (r := r) (by norm_num) hr2 hκ (le_max_right _ _) (hf1.trans hsp.2)

/-- Refutation of the universally quantified weighted second-type super-Poincaré claim under the
literal threshold condition `thm4ThresholdCondLiteral`. -/
theorem theorem_4_1_weight2_disproof_literal :
    ¬ (∀ (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i) (hsum : Summable α) (hαInf : 0 < αInf)
        (γ : ℕ → ℝ), (∀ i, 1 ≤ γ i) →
        ∃ β : ℝ → ℝ, ∃ c : ℕ → ℝ,
          ∀ r > 0, ∀ n,
            (1 ≤ n → thm4ThresholdCondLiteral α αInf γ r n →
              (∀ m, 1 ≤ m → thm4ThresholdCondLiteral α αInf γ r m → n ≤ m) →
              (∀ f : InfiniteSimplex → ℝ, IsCylindricalC 1 f →
                ∫ y, f y ^ 2 ∂infiniteDirichletMeasure α αInf hα hsum hαInf ≤
                  r * weightedSecondTypeFormInf α αInf hα hsum hαInf n γ f f +
                  β r * (∫ y, |f y| ∂infiniteDirichletMeasure α αInf hα hsum hαInf) ^ 2) ∧
              β r ≤ c n * (r / 2) ^ (-thm4Exponent α αInf n))) := by
  intro hall
  refine thm4_witness_unbounded_refute (fun n r ↦ thm4ThresholdCondLiteral witnessAlpha 2
      witnessGammaGrow r n) (fun r hr ↦ ?_)
    (hall witnessAlpha 2 witnessAlpha_pos witnessAlpha_summable (by norm_num)
      witnessGammaGrow fun i ↦ by rw [witnessGammaGrow_def]; linarith)
  rw [thm4ThresholdCondLiteral_iff, sum_range_witnessAlpha, ciInf_witnessGammaGrow]
  norm_num
  linarith

/-- Refutation of the proof-variant weighted second-type super-Poincaré claim under
`thm4ThresholdCondProof` and positive constants `0 < c n`. -/
theorem theorem_4_1_weight2_disproof_proof_variant :
    ¬ (∀ (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i) (hsum : Summable α) (hαInf : 0 < αInf)
        (γ : ℕ → ℝ), (∀ i, 1 ≤ γ i) →
        ∃ β : ℝ → ℝ, ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧
          ∀ r > 0, ∀ n,
            (1 ≤ n → thm4ThresholdCondProof α αInf γ r n →
              (∀ m, 1 ≤ m → thm4ThresholdCondProof α αInf γ r m → n ≤ m) →
              (∀ f : InfiniteSimplex → ℝ, IsCylindricalC 1 f →
                ∫ y, f y ^ 2 ∂infiniteDirichletMeasure α αInf hα hsum hαInf ≤
                  r * weightedSecondTypeFormInf α αInf hα hsum hαInf n γ f f +
                  β r * (∫ y, |f y| ∂infiniteDirichletMeasure α αInf hα hsum hαInf) ^ 2) ∧
              β r ≤ c n * (r / 2) ^ (-thm4Exponent α αInf n))) := by
  intro hall
  obtain ⟨β, c, _, h⟩ := hall witnessAlpha 2 witnessAlpha_pos witnessAlpha_summable
    (by norm_num) witnessGammaGrow fun i ↦ by rw [witnessGammaGrow_def]; linarith
  refine thm4_witness_unbounded_refute (fun n r ↦ thm4ThresholdCondProof witnessAlpha 2
      witnessGammaGrow r n) (fun r hr ↦ ?_) ⟨β, c, h⟩
  rw [thm4ThresholdCondProof_iff, sum_range_witnessAlpha, ciInf_witnessGammaGrow]
  norm_num
  linarith

end Papers.arxiv_1810_09359
