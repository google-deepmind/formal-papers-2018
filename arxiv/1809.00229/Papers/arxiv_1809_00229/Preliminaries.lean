module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Sh. Ilyasov, N. F. Valeev, "On an
   inverse spectral problem and a generalized Sturm's nodal theorem for nonlinear boundary value
   problems", arXiv:1809.00229, https://arxiv.org/abs/1809.00229. Original paper copyright (c)
   2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1809_00229.Defs
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.SturmLiouville.Basic
import PaperLib.Analysis.SturmLiouville.Perturbation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.MetricSpace.Holder

/-!
# Section 2 Preliminaries and Section 1 Remarks (`arXiv:1809.00229`)

Formalizes the Section 2 spectral preliminaries and Section 1 remarks under standard Lean axioms:

* `Papers.arxiv_1809_00229.prop2_eigenfunction_wkp_two_le`,
  `Papers.arxiv_1809_00229.prop2_eigenfunction_wkp_two_bounded`: uniform `W^{2,2}(0, π)`
  boundedness of normalized eigenfunctions along `L²`-bounded potentials with bounded eigenvalues
  (Proposition 1, ).
* `Papers.arxiv_1809_00229.ibp_slBilinForm_of_wkp_two`: integration by parts identity on
  `(0, π)` relating `SturmLiouville.slBilinForm` to `∫ (-w'' + q w) * v` for `W^{2,2}(0, π)`
  functions satisfying the separated boundary conditions.
* `Papers.arxiv_1809_00229.lem2_uniformly_semibounded_below`,
  `Papers.arxiv_1809_00229.lem2_wkp_uniformly_semibounded_below`,
  `Papers.arxiv_1809_00229.cor2_eigval_one_bounded_below`: uniform semi-boundedness below of
  the Sturm–Liouville operator on `L²`-bounded potential sets `B` and uniform lower boundedness
  of `λ_1(q)` on `B` (Lemma 2 and Corollary 2).
* `Papers.arxiv_1809_00229.lem3_hasStrictFDerivAt_slEigval`,
  `Papers.arxiv_1809_00229.lem3_hasFDerivAt_slEigval`,
  `Papers.arxiv_1809_00229.lem3_continuous_eigvalDeriv`,
  `Papers.arxiv_1809_00229.lem3_contDiff_slEigval`,
  `Papers.arxiv_1809_00229.lem3_unnormalized_deriv`: continuous Fréchet differentiability of
  `λ_k(·)` on `L²(0, π)` and the unnormalized derivative formula `Dλ_k(q)(h)` (Lemma 3).
* `Papers.arxiv_1809_00229.remark1_trivial_case`: triviality of `P(k)` at `λ = λ_k(q₀)`
  (Remark 2, L203-205).
* `Papers.arxiv_1809_00229.remark2_wkp_two_holder_deriv`,
  `Papers.arxiv_1809_00229.remark2_c1_half_regularity_slEigvec`,
  `Papers.arxiv_1809_00229.remark2_c1_half_regularity_nonlinear`: `C^{1, 1/2}([0, π])`
  (and `C^{1, β}([0, π])` for every `β ∈ (0, 1/2]`) Hölder regularity of eigenfunctions and weak
  solutions of `(NP_δ)` (Remark 3, L206-208).

## Source correspondence

* `main.tex` (Remark 2, L203-205; Remark 3, L206-208; Proposition 1
  , L256-258; Lemma 2 , L290-295; Corollary 2 ,
  L345-347; Lemma 3  and , L349-355).

## Formalization Notes

* Separated-boundary domain in Remark 3 (`L207`): weak solutions for `sin α ≠ 0` belong to
  `EnergySpace Real.pi_pos α α` rather than `W^{1,2}_0(0, π)`; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_1809_00229

section Proposition2

/-- If `(q j)` is bounded by `R` in `L²(0, π)` and `(slEigval α (q j) k)` is bounded by `Λ` in `ℝ`,
then `(slEigvecWkp α (q j) k)` is uniformly bounded in `W^{2,2}(0, π)`. -/
theorem prop2_eigenfunction_wkp_two_le (α : ℝ) {ι : Type*}
    (q : ι → SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) {R Λ : ℝ}
    (hq : ∀ j, ‖q j‖ ≤ R) (hlam : ∀ j, |slEigval α (q j) k| ≤ Λ) :
    ∃ C > 0, ∀ j, ‖slEigvecWkp α (q j) k‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := SturmLiouville.exists_norm_wkp_two_le_of_eigenpair Real.pi_pos α α R Λ
  refine ⟨C, hC, fun j ↦ ?_⟩
  let w := slEigvecWkp α (q j) k
  have hw_mem :
      TauCeti.Wkp.lowerOrder 1 w ∈ SturmLiouville.energySubmodule Real.pi_pos α α := by
    rw [lowerOrder_slEigvecWkp]
    exact (slEigvec α (q j) k).2
  have hw_norm : ‖TauCeti.Wkp.value 2 w‖ = 1 := by
    rw [value_slEigvecWkp]
    exact norm_energyValL_slEigvec α (q j) k
  refine hbound (q j) (slEigval α (q j) k) w hw_mem (hq j) (hlam j) hw_norm fun v ↦ ?_
  have hu : (⟨TauCeti.Wkp.lowerOrder 1 w, hw_mem⟩ :
      SturmLiouville.EnergySpace Real.pi_pos α α) = slEigvec α (q j) k :=
    Subtype.ext (lowerOrder_slEigvecWkp α (q j) k)
  rw [hu, value_slEigvecWkp, slEigval_apply, slEigvec_apply]
  exact SturmLiouville.slBilinForm_eigvec Real.pi_pos α α (q j) (k - 1) v

/-- If `(q j)` is bounded in `L²(0, π)` and `(slEigval α (q j) k)` is bounded in `ℝ`, then
`(slEigvecWkp α (q j) k)` is bounded in `W^{2,2}(0, π)`. -/
theorem prop2_eigenfunction_wkp_two_bounded (α : ℝ) {ι : Type*}
    (q : ι → SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ)
    (hq : Bornology.IsBounded (Set.range q))
    (hlam : Bornology.IsBounded (Set.range fun j ↦ slEigval α (q j) k)) :
    Bornology.IsBounded (Set.range fun j ↦ slEigvecWkp α (q j) k) := by
  obtain ⟨R, hR⟩ := hq.exists_norm_le
  obtain ⟨Λ, hΛ⟩ := hlam.exists_norm_le
  obtain ⟨C, _, hC⟩ := prop2_eigenfunction_wkp_two_le α q k
    (fun j ↦ hR (q j) ⟨j, rfl⟩)
    (fun j ↦ by simpa only [Real.norm_eq_abs] using hΛ (slEigval α (q j) k) ⟨j, rfl⟩)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact hC j

end Proposition2

section IntegrationByPartsAndLemma2

private lemma integrable_l2_mul_energyFun_prod {α : ℝ}
    (q : SturmLiouville.IntervalL2 0 Real.pi)
    (u v : SturmLiouville.EnergySpace Real.pi_pos α α) :
    MeasureTheory.Integrable (fun x ↦ q x * energyFun u x * energyFun v x)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  have hcont : Continuous (fun x ↦ energyFun u x * energyFun v x) :=
    (continuous_energyFun u).mul (continuous_energyFun v)
  have hbdd : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
      ‖energyFun u x * energyFun v x‖ ≤
        ‖SturmLiouville.energyRepL Real.pi_pos α α u‖ *
        ‖SturmLiouville.energyRepL Real.pi_pos α α v‖ :=
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by
        simpa only [energyFun_apply, Real.norm_eq_abs] using
          (SturmLiouville.energyRepL Real.pi_pos α α u).norm_coe_le_norm
            (Set.projIcc 0 Real.pi Real.pi_pos.le x))
        (by
        simpa only [energyFun_apply, Real.norm_eq_abs] using
          (SturmLiouville.energyRepL Real.pi_pos α α v).norm_coe_le_norm
            (Set.projIcc 0 Real.pi Real.pi_pos.le x))
        (abs_nonneg _) (norm_nonneg _)
  exact (((MeasureTheory.Lp.memLp q).integrable one_le_two).bdd_mul
    hcont.aestronglyMeasurable hbdd).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)

private lemma deriv_eq_neg_cos_div_sin {u u' α : ℝ} (hsin : Real.sin α ≠ 0)
    (hbc : u * Real.cos α + u' * Real.sin α = 0) :
    u' = -(Real.cos α / Real.sin α) * u := by
  have hsum : u' + (Real.cos α / Real.sin α) * u = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hsin
    calc (u' + (Real.cos α / Real.sin α) * u) * Real.sin α
        = u * Real.cos α + u' * Real.sin α := by field_simp [hsin]; ring
      _ = 0 := hbc
  linarith

/-- Integration by parts identity on `(0, π)` for any `w ∈ W^{2,2}(0, π)` belonging to
`energySubmodule Real.pi_pos α α` and satisfying the separated boundary conditions at `0` and
`π`. -/
theorem ibp_slBilinForm_of_wkp_two (α : ℝ)
    (q : SturmLiouville.IntervalL2 0 Real.pi)
    (w : TauCeti.Wkp MeasureTheory.volume (SturmLiouville.IntervalDomain 0 Real.pi) 2 2)
    (hw_mem : TauCeti.Wkp.lowerOrder 1 w ∈ SturmLiouville.energySubmodule Real.pi_pos α α)
    (hlbc : TauCeti.W1p.intervalRepresentativeL Real.pi_pos
        (TauCeti.Wkp.lowerOrder 1 w) ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ * Real.cos α +
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
        ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ * Real.sin α = 0)
    (hrbc : TauCeti.W1p.intervalRepresentativeL Real.pi_pos
        (TauCeti.Wkp.lowerOrder 1 w) ⟨Real.pi, right_mem_Icc.2 Real.pi_pos.le⟩ * Real.cos α +
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
        ⟨Real.pi, right_mem_Icc.2 Real.pi_pos.le⟩ * Real.sin α = 0)
    (v : SturmLiouville.EnergySpace Real.pi_pos α α) :
    SturmLiouville.slBilinForm Real.pi_pos α α q ⟨TauCeti.Wkp.lowerOrder 1 w, hw_mem⟩ v =
      ∫ x in Set.Ioo (0 : ℝ) Real.pi,
        (-(TauCeti.Wkp.iteratedGradient 1 w x 1) + q x * TauCeti.Wkp.value 2 w x) *
          energyFun v x := by
  let u : SturmLiouville.EnergySpace Real.pi_pos α α := ⟨TauCeti.Wkp.lowerOrder 1 w, hw_mem⟩
  let dw : SturmLiouville.IntervalH1 0 Real.pi := TauCeti.Wkp.derivW1pL 0 Real.pi 2 w
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub Real.pi_pos dw
    (v : SturmLiouville.IntervalH1 0 Real.pi)
  have hL : ∫ t in (0 : ℝ)..Real.pi,
        TauCeti.W1p.intervalRepresentativeL Real.pi_pos dw
          (Set.projIcc 0 Real.pi Real.pi_pos.le t) *
          TauCeti.W1p.gradient (v : SturmLiouville.IntervalH1 0 Real.pi) t =
      ∫ x in Set.Ioo (0 : ℝ) Real.pi,
        TauCeti.W1p.gradient (u : SturmLiouville.IntervalH1 0 Real.pi) x *
          TauCeti.W1p.gradient (v : SturmLiouville.IntervalH1 0 Real.pi) x := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_congr_ae
      ((TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL Real.pi_pos w).mono
        fun _ ht ↦ by
          dsimp only at ht ⊢
          rw [← TauCeti.Wkp.derivIntervalRepresentativeL_def Real.pi_pos w, ← ht])
  have hR : ∫ t in (0 : ℝ)..Real.pi,
        TauCeti.W1p.gradient dw t *
          TauCeti.W1p.intervalRepresentativeL Real.pi_pos
            (v : SturmLiouville.IntervalH1 0 Real.pi)
            (Set.projIcc 0 Real.pi Real.pi_pos.le t) =
      ∫ x in Set.Ioo (0 : ℝ) Real.pi,
        TauCeti.Wkp.iteratedGradient 1 w x 1 * energyFun v x := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae w] with x hx
    rw [hx, energyFun_apply, SturmLiouville.energyRepL_apply]
  have hbdry :
      (TauCeti.W1p.intervalTraceL Real.pi_pos dw).2 *
        (TauCeti.W1p.intervalTraceL Real.pi_pos (v : SturmLiouville.IntervalH1 0 Real.pi)).2 -
      (TauCeti.W1p.intervalTraceL Real.pi_pos dw).1 *
        (TauCeti.W1p.intervalTraceL Real.pi_pos (v : SturmLiouville.IntervalH1 0 Real.pi)).1 +
      SturmLiouville.boundaryPairing Real.pi_pos α α u v = 0 := by
    rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply,
      ← TauCeti.Wkp.derivIntervalRepresentativeL_def Real.pi_pos w,
      SturmLiouville.boundaryPairing_apply]
    dsimp only
    by_cases hα : Real.sin α = 0
    · have hv0 := (SturmLiouville.mem_energySubmodule_iff Real.pi_pos α α _).mp v.2 |>.1 hα
      have hvpi := (SturmLiouville.mem_energySubmodule_iff Real.pi_pos α α _).mp v.2 |>.2 hα
      simp only [hα, ↓reduceIte, hv0, hvpi, mul_zero, sub_self, neg_zero, add_zero]
    · simp only [hα, ↓reduceIte]
      rw [deriv_eq_neg_cos_div_sin hα hlbc, deriv_eq_neg_cos_div_sin hα hrbc]
      dsimp only [u]
      ring
  have hi_sec : Integrable
      (fun x ↦ -(TauCeti.Wkp.iteratedGradient 1 w x 1 * energyFun v x))
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    refine (((MeasureTheory.Lp.memLp (TauCeti.W1p.gradient dw)).integrable_mul
      (MeasureTheory.Lp.memLp (TauCeti.W1p.value (v : SturmLiouville.IntervalH1 0 Real.pi))))
      |>.congr ?_).neg
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae w,
      energyValL_ae_eq_energyFun v] with x hx1 hx2
    dsimp only [Pi.mul_apply]
    rw [hx1, ← SturmLiouville.energyValL_apply Real.pi_pos α α v, hx2]
  have hi_q : Integrable (fun x ↦ q x * TauCeti.Wkp.value 2 w x * energyFun v x)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    refine (integrable_l2_mul_energyFun_prod q u v).congr ?_
    filter_upwards [energyValL_ae_eq_energyFun u] with x hx
    rw [← hx, SturmLiouville.energyValL_apply, TauCeti.Wkp.value_lowerOrder_one]
  have hpot_eq : (∫ x in Set.Ioo (0 : ℝ) Real.pi,
        q x * TauCeti.W1p.value (u : SturmLiouville.IntervalH1 0 Real.pi) x *
          TauCeti.W1p.value (v : SturmLiouville.IntervalH1 0 Real.pi) x) =
      ∫ x in Set.Ioo (0 : ℝ) Real.pi, q x * TauCeti.Wkp.value 2 w x * energyFun v x := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [energyValL_ae_eq_energyFun v] with x hx
    rw [TauCeti.Wkp.value_lowerOrder_one, ← SturmLiouville.energyValL_apply Real.pi_pos α α v, hx]
  have hsum_int :
      -(∫ x in Set.Ioo (0 : ℝ) Real.pi,
          TauCeti.Wkp.iteratedGradient 1 w x 1 * energyFun v x) +
        (∫ x in Set.Ioo (0 : ℝ) Real.pi, q x * TauCeti.Wkp.value 2 w x * energyFun v x) =
      ∫ x in Set.Ioo (0 : ℝ) Real.pi,
        (-(TauCeti.Wkp.iteratedGradient 1 w x 1) + q x * TauCeti.Wkp.value 2 w x) *
          energyFun v x := by
    rw [← MeasureTheory.integral_neg, ← MeasureTheory.integral_add hi_sec hi_q]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hbilin := SturmLiouville.slBilinForm_apply_eq_integral_value Real.pi_pos α α q u v
  rw [hL, hR] at hibp
  linarith [hbilin, hibp, hbdry, hpot_eq, hsum_int]

/-- On any bounded subset `B ⊆ L²(0, π)`, the Sturm–Liouville quadratic form `slBilinForm` is
uniformly bounded below on `L²`-unit vectors. -/
theorem lem2_uniformly_semibounded_below (α : ℝ)
    {B : Set (SturmLiouville.IntervalL2 0 Real.pi)} (hB : Bornology.IsBounded B) :
    ∃ μ : ℝ, ∀ q ∈ B, ∀ u : SturmLiouville.EnergySpace Real.pi_pos α α,
      ‖SturmLiouville.energyValL Real.pi_pos α α u‖ = 1 →
      μ ≤ SturmLiouville.slBilinForm Real.pi_pos α α q u u := by
  obtain ⟨R, hR⟩ := hB.exists_norm_le
  refine ⟨-SturmLiouville.coerciveShift 0 Real.pi α α (max R 0), fun q hq u hu ↦ ?_⟩
  have hcoerc := SturmLiouville.half_norm_sq_le_slBilinForm_add_coerciveShift Real.pi_pos α α q
    ((hR q hq).trans (le_max_left R 0)) u
  rw [hu, one_pow, mul_one] at hcoerc
  linarith [sq_nonneg ‖u‖]

/-- On any bounded subset `B ⊆ L²(0, π)`, `⟪L[q] w, w⟫ = ∫ (-w'' + q w) * w` is uniformly bounded
below over `q ∈ B` and `L²`-unit functions `w ∈ W^{2,2}(0, π)` satisfying the separated boundary
conditions. -/
theorem lem2_wkp_uniformly_semibounded_below (α : ℝ)
    {B : Set (SturmLiouville.IntervalL2 0 Real.pi)} (hB : Bornology.IsBounded B) :
    ∃ μ : ℝ, ∀ q ∈ B,
      ∀ (w : TauCeti.Wkp MeasureTheory.volume (SturmLiouville.IntervalDomain 0 Real.pi) 2 2),
        TauCeti.Wkp.lowerOrder 1 w ∈ SturmLiouville.energySubmodule Real.pi_pos α α →
      (TauCeti.W1p.intervalRepresentativeL Real.pi_pos
          (TauCeti.Wkp.lowerOrder 1 w) ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ * Real.cos α +
        TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
          ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ * Real.sin α = 0) →
      (TauCeti.W1p.intervalRepresentativeL Real.pi_pos
          (TauCeti.Wkp.lowerOrder 1 w) ⟨Real.pi, right_mem_Icc.2 Real.pi_pos.le⟩ * Real.cos α +
        TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
          ⟨Real.pi, right_mem_Icc.2 Real.pi_pos.le⟩ * Real.sin α = 0) →
      ‖TauCeti.Wkp.value 2 w‖ = 1 →
      μ ≤ ∫ x in Set.Ioo (0 : ℝ) Real.pi,
        (-(TauCeti.Wkp.iteratedGradient 1 w x 1) + q x * TauCeti.Wkp.value 2 w x) *
          TauCeti.Wkp.value 2 w x := by
  obtain ⟨μ, hμ⟩ := lem2_uniformly_semibounded_below α hB
  refine ⟨μ, fun q hq w hw_mem hlbc hrbc hw_norm ↦ ?_⟩
  let u : SturmLiouville.EnergySpace Real.pi_pos α α := ⟨TauCeti.Wkp.lowerOrder 1 w, hw_mem⟩
  have hu_norm : ‖SturmLiouville.energyValL Real.pi_pos α α u‖ = 1 := by
    rwa [SturmLiouville.energyValL_apply, TauCeti.Wkp.value_lowerOrder_one]
  have hibp := ibp_slBilinForm_of_wkp_two α q w hw_mem hlbc hrbc u
  have hcongr :
      (∫ x in Set.Ioo (0 : ℝ) Real.pi,
        (-(TauCeti.Wkp.iteratedGradient 1 w x 1) + q x * TauCeti.Wkp.value 2 w x) *
          energyFun u x) =
      ∫ x in Set.Ioo (0 : ℝ) Real.pi,
        (-(TauCeti.Wkp.iteratedGradient 1 w x 1) + q x * TauCeti.Wkp.value 2 w x) *
          TauCeti.Wkp.value 2 w x := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [energyValL_ae_eq_energyFun u] with x hx
    rw [← hx, SturmLiouville.energyValL_apply, TauCeti.Wkp.value_lowerOrder_one]
  rw [← hcongr, ← hibp]
  exact hμ q hq u hu_norm

/-- For any bounded subset `B ⊆ L²(0, π)`, the principal eigenvalue `slEigval α q 1` is uniformly
bounded below on `B`. -/
theorem cor2_eigval_one_bounded_below (α : ℝ)
    {B : Set (SturmLiouville.IntervalL2 0 Real.pi)} (hB : Bornology.IsBounded B) :
    ∃ μ : ℝ, ∀ q ∈ B, μ ≤ slEigval α q 1 := by
  obtain ⟨μ, hμ⟩ := lem2_uniformly_semibounded_below α hB
  refine ⟨μ, fun q hq ↦ ?_⟩
  have heig := SturmLiouville.slBilinForm_eigvec Real.pi_pos α α q 0 (slEigvec α q 1)
  have hnorm := norm_energyValL_slEigvec α q 1
  rw [slEigvec_apply, real_inner_self_eq_norm_sq, ← slEigvec_apply α q 1, hnorm, one_pow,
    mul_one, ← slEigval_apply α q 1] at heig
  rw [← heig]
  exact hμ q hq (slEigvec α q 1) hnorm

end IntegrationByPartsAndLemma2

section Lemma3

/-- Strict Fréchet differentiability of `q ↦ slEigval α q k` at every `q₀ ∈ L²(0, π)` with
derivative `SturmLiouville.eigvalDeriv Real.pi_pos α α q₀ (k - 1)`. -/
theorem lem3_hasStrictFDerivAt_slEigval (α : ℝ)
    (q₀ : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    HasStrictFDerivAt (fun q : SturmLiouville.IntervalL2 0 Real.pi ↦ slEigval α q k)
      (SturmLiouville.eigvalDeriv Real.pi_pos α α q₀ (k - 1)) q₀ := by
  have hfun : (fun q : SturmLiouville.IntervalL2 0 Real.pi ↦ slEigval α q k) =
      fun q ↦ SturmLiouville.eigval Real.pi_pos α α q (k - 1) :=
    funext fun q ↦ slEigval_apply α q k
  rw [hfun]
  exact SturmLiouville.hasStrictFDerivAt_eigval Real.pi_pos α α q₀ (k - 1)

/-- Fréchet differentiability of `q ↦ slEigval α q k` at every `q ∈ L²(0, π)` with derivative
`SturmLiouville.eigvalDeriv Real.pi_pos α α q (k - 1)`. -/
theorem lem3_hasFDerivAt_slEigval (α : ℝ)
    (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    HasFDerivAt (fun p : SturmLiouville.IntervalL2 0 Real.pi ↦ slEigval α p k)
      (SturmLiouville.eigvalDeriv Real.pi_pos α α q (k - 1)) q :=
  (lem3_hasStrictFDerivAt_slEigval α q k).hasFDerivAt

/-- Continuity of `q ↦ eigvalDeriv Real.pi_pos α α q (k - 1)` on `L²(0, π)`. -/
theorem lem3_continuous_eigvalDeriv (α : ℝ) (k : ℕ) :
    Continuous (fun q : SturmLiouville.IntervalL2 0 Real.pi ↦
      SturmLiouville.eigvalDeriv Real.pi_pos α α q (k - 1)) :=
  SturmLiouville.continuous_eigvalDeriv Real.pi_pos α α (k - 1)

/-- Continuous Fréchet differentiability (`ContDiff ℝ 1`) of `q ↦ slEigval α q k` on `L²(0, π)`. -/
theorem lem3_contDiff_slEigval (α : ℝ) (k : ℕ) :
    ContDiff ℝ 1 (fun q : SturmLiouville.IntervalL2 0 Real.pi ↦ slEigval α q k) := by
  have hfun : (fun q : SturmLiouville.IntervalL2 0 Real.pi ↦ slEigval α q k) =
      fun q ↦ SturmLiouville.eigval Real.pi_pos α α q (k - 1) :=
    funext fun q ↦ slEigval_apply α q k
  rw [hfun]
  exact SturmLiouville.contDiff_eigval Real.pi_pos α α (k - 1)

/-- For any nonzero eigenfunction `φ` associated with `slEigval α q k`, the Fréchet derivative
satisfies `Dλ_k(q)(h) = (1 / ‖φ‖²_{L²}) ∫₀^π φ(x)² h(x) dx`. -/
theorem lem3_unnormalized_deriv (α : ℝ)
    (q h : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ)
    (φ : SturmLiouville.EnergySpace Real.pi_pos α α) (hφ_ne : φ ≠ 0)
    (hφ_eig : ∀ v : SturmLiouville.EnergySpace Real.pi_pos α α,
      SturmLiouville.slBilinForm Real.pi_pos α α q φ v =
        slEigval α q k * ⟪SturmLiouville.energyValL Real.pi_pos α α φ,
          SturmLiouville.energyValL Real.pi_pos α α v⟫_ℝ) :
    SturmLiouville.eigvalDeriv Real.pi_pos α α q (k - 1) h =
      (1 / ‖SturmLiouville.energyValL Real.pi_pos α α φ‖ ^ 2) *
        ∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun φ x ^ 2 * h x := by
  obtain ⟨c, hc⟩ := SturmLiouville.eigvec_eq_smul_of_slBilinForm_eq Real.pi_pos α α q (k - 1) φ
    (fun v ↦ by rw [← slEigval_apply α q k]; exact hφ_eig v)
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hφ_ne
    rw [hc, hc0, zero_smul]
  have hnorm_sq : ‖SturmLiouville.energyValL Real.pi_pos α α φ‖ ^ 2 = c ^ 2 := by
    rw [hc, map_smul, norm_smul, Real.norm_eq_abs,
      SturmLiouville.norm_energyValL_eigvec Real.pi_pos α α q (k - 1), mul_one, sq_abs]
  have hint :
      (∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun φ x ^ 2 * h x) =
        c ^ 2 * SturmLiouville.eigvalDeriv Real.pi_pos α α q (k - 1) h := by
    rw [eigvalDeriv_apply_slEigvec q h k, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hc, ← slEigvec_apply α q k, energyFun_smul]
    ring
  rw [hnorm_sq, hint]
  field_simp [hc_ne]

end Lemma3

section Remarks

/-- When `λ = λ_k(q₀)`, the inverse spectral minimization problem `P(k)` has `q₀` as its unique
solution. -/
theorem remark1_trivial_case (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (k : ℕ) (qHat : SturmLiouville.IntervalL2 0 Real.pi) :
    IsInverseSpectralMin α q₀ k (slEigval α q₀ k) qHat ↔ qHat = q₀ := by
  rw [isInverseSpectralMin_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle : ‖q₀ - qHat‖ ≤ 0 := by
      simpa only [sub_self, norm_zero] using hmin q₀ rfl
    have h0 : ‖q₀ - qHat‖ = 0 := le_antisymm hle (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  · rintro rfl
    exact ⟨rfl, fun q _ ↦ by simpa only [sub_self, norm_zero] using norm_nonneg (qHat - q)⟩

private lemma dist_derivRep_le_of_le
    (w : TauCeti.Wkp MeasureTheory.volume (SturmLiouville.IntervalDomain 0 Real.pi) 2 2)
    {x y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) Real.pi) (hx : x ∈ Set.Icc (0 : ℝ) Real.pi)
    (hyx : y ≤ x) :
    dist
      (TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
        (Set.projIcc 0 Real.pi Real.pi_pos.le x))
      (TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
        (Set.projIcc 0 Real.pi Real.pi_pos.le y)) ≤
      ‖TauCeti.Wkp.iteratedGradient 1 w‖ * dist x y ^ (1 / 2 : ℝ) := by
  let dw : SturmLiouville.IntervalH1 0 Real.pi := TauCeti.Wkp.derivW1pL 0 Real.pi 2 w
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub Real.pi_pos dw
    ⟨y, hy⟩ ⟨x, hx⟩
  rw [← TauCeti.Wkp.derivIntervalRepresentativeL_def Real.pi_pos w] at hftc
  have hsub : TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
        (Set.projIcc 0 Real.pi Real.pi_pos.le x) -
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
        (Set.projIcc 0 Real.pi Real.pi_pos.le y) =
      ∫ r in Set.Ioo y x, TauCeti.W1p.gradient dw r := by
    rw [Set.projIcc_of_mem Real.pi_pos.le hx, Set.projIcc_of_mem Real.pi_pos.le hy, ← hftc,
      intervalIntegral.integral_of_le hyx, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hnorm_dw : ‖TauCeti.W1p.gradient dw‖ ≤ ‖TauCeti.Wkp.iteratedGradient 1 w‖ := by
    refine MeasureTheory.Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae w] with r hr
    rw [hr, Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs, norm_one, mul_one] using
      (TauCeti.Wkp.iteratedGradient 1 w r).le_opNorm (1 : ℝ)
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo y x)) :=
    Real.isFiniteMeasure_restrict_Ioo y x
  have hg_mem : MemLp (TauCeti.W1p.gradient dw : ℝ → ℝ) (ENNReal.ofReal 2)
      (MeasureTheory.volume.restrict (Set.Ioo y x)) := by
    simpa using (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient dw)).mono_measure
      (MeasureTheory.Measure.restrict_mono (Set.Ioo_subset_Ioo hy.1 hx.2) le_rfl)
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2)
      (MeasureTheory.volume.restrict (Set.Ioo y x)) :=
    memLp_const 1
  have hcs :=
    MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h1_mem hg_mem
  have h1_int : (∫ _ in Set.Ioo y x, ‖(1 : ℝ)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      dist x y ^ (1 / 2 : ℝ) := by
    have hval : ∫ _ in Set.Ioo y x, ‖(1 : ℝ)‖ ^ (2 : ℝ) = dist x y := by
      simp only [norm_one, Real.one_rpow, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo_of_le hyx, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    rw [hval]
  have hg_int : (∫ r in Set.Ioo y x, ‖TauCeti.W1p.gradient dw r‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ‖TauCeti.Wkp.iteratedGradient 1 w‖ := by
    have hsq : ∫ r in Set.Ioo y x, ‖TauCeti.W1p.gradient dw r‖ ^ (2 : ℝ) ≤
        ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2 := by
      have h1 := MeasureTheory.Lp.setIntegral_norm_sq_le_norm_sq (TauCeti.W1p.gradient dw)
        (Set.Ioo_subset_Ioo hy.1 hx.2)
      have h2 : ‖TauCeti.W1p.gradient dw‖ ^ 2 ≤ ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_dw 2
      simpa only [Real.rpow_two] using h1.trans h2
    calc (∫ r in Set.Ioo y x, ‖TauCeti.W1p.gradient dw r‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg
            (norm_nonneg _) _) hsq (by norm_num)
      _ = ‖TauCeti.Wkp.iteratedGradient 1 w‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          norm_num
  have hlhs : ∫ r in Set.Ioo y x, ‖(1 : ℝ)‖ * ‖TauCeti.W1p.gradient dw r‖ =
      ∫ r in Set.Ioo y x, |TauCeti.W1p.gradient dw r| := by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    dsimp only
    rw [norm_one, one_mul, Real.norm_eq_abs]
  rw [h1_int, hlhs] at hcs
  calc dist
        (TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
          (Set.projIcc 0 Real.pi Real.pi_pos.le x))
        (TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
          (Set.projIcc 0 Real.pi Real.pi_pos.le y))
      = |∫ r in Set.Ioo y x, TauCeti.W1p.gradient dw r| := by rw [Real.dist_eq, hsub]
    _ ≤ ∫ r in Set.Ioo y x, |TauCeti.W1p.gradient dw r| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ dist x y ^ (1 / 2 : ℝ) *
          (∫ r in Set.Ioo y x, ‖TauCeti.W1p.gradient dw r‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
    _ ≤ dist x y ^ (1 / 2 : ℝ) * ‖TauCeti.Wkp.iteratedGradient 1 w‖ :=
        mul_le_mul_of_nonneg_left hg_int (Real.rpow_nonneg dist_nonneg _)
    _ = ‖TauCeti.Wkp.iteratedGradient 1 w‖ * dist x y ^ (1 / 2 : ℝ) := mul_comm _ _

/-- For every `w ∈ W^{2,2}(0, π)`, its continuous derivative
`derivIntervalRepresentativeL Real.pi_pos w` is `(1 / 2)`-Hölder continuous on `[0, π]` with
constant `‖TauCeti.Wkp.iteratedGradient 1 w‖₊`, and hence `β`-Hölder continuous on `[0, π]` for
every `β ∈ (0, 1 / 2]`. -/
theorem remark2_wkp_two_holder_deriv
    (w : TauCeti.Wkp MeasureTheory.volume (SturmLiouville.IntervalDomain 0 Real.pi) 2 2) :
    HolderOnWith ‖TauCeti.Wkp.iteratedGradient 1 w‖₊ (1 / 2)
        (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
          (Set.projIcc 0 Real.pi Real.pi_pos.le t)) (Set.Icc 0 Real.pi) ∧
      ∀ β ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ C : ℝ≥0,
        HolderOnWith C β.toNNReal
          (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
            (Set.projIcc 0 Real.pi Real.pi_pos.le t)) (Set.Icc 0 Real.pi) := by
  have hhalf : HolderOnWith ‖TauCeti.Wkp.iteratedGradient 1 w‖₊ (1 / 2)
      (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
        (Set.projIcc 0 Real.pi Real.pi_pos.le t)) (Set.Icc 0 Real.pi) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rcases le_total y x with hyx | hxy
    · simpa using dist_derivRep_le_of_le w hy hx hyx
    · rw [dist_comm, dist_comm x y]
      simpa using dist_derivRep_le_of_le w hx hy hxy
  refine ⟨hhalf, fun β hβ ↦ ?_⟩
  have hdiam : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, ∀ y ∈ Set.Icc (0 : ℝ) Real.pi,
      edist x y ≤ (Real.toNNReal Real.pi : ℝ≥0) := fun x hx y hy ↦ by
    rw [edist_dist, ENNReal.coe_nnreal_eq, Real.coe_toNNReal Real.pi Real.pi_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  exact ⟨_, hhalf.of_le hdiam (by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal β hβ.1.le]
    exact hβ.2)⟩

/-- For every potential `q ∈ L²(0, π)` and `k`, `energyFun (slEigvec α q k)` is `C¹` on `(0, π)`
and differentiable on `[0, π]` with `(1 / 2)`-Hölder (and `β`-Hölder for every `β ∈ (0, 1 / 2]`)
continuous derivative on `[0, π]`. -/
theorem remark2_c1_half_regularity_slEigvec (α : ℝ)
    (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    let u' : ℝ → ℝ := fun t ↦
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (slEigvecWkp α q k)
        (Set.projIcc 0 Real.pi Real.pi_pos.le t)
    ContDiffOn ℝ 1 (energyFun (slEigvec α q k)) (Set.Ioo 0 Real.pi) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt (energyFun (slEigvec α q k)) (u' x) x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
        HasDerivWithinAt (energyFun (slEigvec α q k)) (u' x) (Set.Icc 0 Real.pi) x) ∧
      (∃ C : ℝ≥0, HolderOnWith C (1 / 2) u' (Set.Icc 0 Real.pi)) ∧
      (∀ β ∈ Set.Ioc (0 : ℝ) (1 / 2),
        ∃ C : ℝ≥0, HolderOnWith C β.toNNReal u' (Set.Icc 0 Real.pi)) := by
  intro u'
  have hfun : (fun t ↦ TauCeti.W1p.intervalRepresentativeL Real.pi_pos
      (TauCeti.Wkp.lowerOrder 1 (slEigvecWkp α q k))
      (Set.projIcc 0 Real.pi Real.pi_pos.le t)) = energyFun (slEigvec α q k) := by
    ext t
    rw [lowerOrder_slEigvecWkp, energyFun_apply, SturmLiouville.energyRepL_apply]
  have hcd := TauCeti.Wkp.contDiffOn_intervalRepresentativeL Real.pi_pos (slEigvecWkp α q k)
  rw [hfun] at hcd
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt (energyFun (slEigvec α q k)) (u' x) x := fun x hx ↦ by
    have hd := TauCeti.Wkp.hasDerivAt_intervalRepresentativeL Real.pi_pos (slEigvecWkp α q k) hx
    rw [hfun] at hd
    simpa only [u', Set.projIcc_of_mem Real.pi_pos.le (Set.Ioo_subset_Icc_self hx)] using hd
  have hode := isSlOdeSolOn_slEigvec α q k
  have hhold := remark2_wkp_two_holder_deriv (slEigvecWkp α q k)
  exact ⟨hcd, hderiv, hode.2.2.2.1, ⟨_, hhold.1⟩, hhold.2⟩

/-- Every weak solution `u` of `(NP_δ)` has `energyFun u` of class `C¹` on `(0, π)` and
differentiable on `[0, π]` with `(1 / 2)`-Hölder (and `β`-Hölder for every `β ∈ (0, 1 / 2]`)
continuous derivative on `[0, π]`. -/
theorem remark2_c1_half_regularity_nonlinear (α : ℝ)
    {q₀ : SturmLiouville.IntervalL2 0 Real.pi} {lam δ : ℝ}
    {u : SturmLiouville.EnergySpace Real.pi_pos α α}
    (hu : IsWeakNonlinearSol α q₀ lam δ u) :
    ∃ u' : ℝ → ℝ,
      ContDiffOn ℝ 1 (energyFun u) (Set.Ioo 0 Real.pi) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt (energyFun u) (u' x) x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
        HasDerivWithinAt (energyFun u) (u' x) (Set.Icc 0 Real.pi) x) ∧
      (∃ C : ℝ≥0, HolderOnWith C (1 / 2) u' (Set.Icc 0 Real.pi)) ∧
      (∀ β ∈ Set.Ioc (0 : ℝ) (1 / 2),
        ∃ C : ℝ≥0, HolderOnWith C β.toNNReal u' (Set.Icc 0 Real.pi)) := by
  obtain ⟨w, hw_lo, -, -, -, hode⟩ := exists_wkp_two_of_isWeakNonlinearSol hu
  let u' : ℝ → ℝ := fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
    (Set.projIcc 0 Real.pi Real.pi_pos.le t)
  have hfun : (fun t ↦ TauCeti.W1p.intervalRepresentativeL Real.pi_pos
      (TauCeti.Wkp.lowerOrder 1 w)
      (Set.projIcc 0 Real.pi Real.pi_pos.le t)) = energyFun u := by
    ext t
    rw [hw_lo, energyFun_apply, SturmLiouville.energyRepL_apply]
  have hcd := TauCeti.Wkp.contDiffOn_intervalRepresentativeL Real.pi_pos w
  rw [hfun] at hcd
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt (energyFun u) (u' x) x := fun x hx ↦ by
    have hd := TauCeti.Wkp.hasDerivAt_intervalRepresentativeL Real.pi_pos w hx
    rw [hfun] at hd
    simpa only [u', Set.projIcc_of_mem Real.pi_pos.le (Set.Ioo_subset_Icc_self hx)] using hd
  have hhold := remark2_wkp_two_holder_deriv w
  exact ⟨u', hcd, hderiv, hode.2.2.2.1, ⟨_, hhold.1⟩, hhold.2⟩

end Remarks

end Papers.arxiv_1809_00229

end
