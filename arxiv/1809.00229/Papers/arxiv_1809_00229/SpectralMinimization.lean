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

import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import PaperLib.Analysis.SturmLiouville.Basic
import PaperLib.Analysis.SturmLiouville.Perturbation
import PaperLib.Analysis.SturmLiouville.PruferCore
import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_1809_00229.Preliminaries
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Existence of Minimizers for the Inverse Spectral Problem `P(k)` (`arXiv:1809.00229`)

Formalizes Theorem 1 `(1°)` of Y. Sh. Ilyasov and N. F. Valeev, *On an inverse spectral problem
and a generalized Sturm's nodal theorem for nonlinear boundary value problems*
(`arXiv:1809.00229`), for all `k ≥ 1` and all `lam : ℝ`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1809_00229.thm1_part1`: for every `α : ℝ`, `q₀ ∈ L²(0, π)`, `k ≥ 1`, and
  `lam : ℝ`, there exists `qHat ∈ L²(0, π)` solving the inverse spectral minimization problem
  `P(k)`.

## Source correspondence

* `main.tex` (, `(1^o)`, L183-189 and Section 3,
  L388-464).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1809_00229

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

section WeakLimitAndSpectralIdentification

private lemma integrable_l2_mul_energyFun_prod {α : ℝ}
    (q : SturmLiouville.IntervalL2 0 Real.pi)
    (u v : SturmLiouville.EnergySpace Real.pi_pos α α) :
    Integrable (fun x ↦ q x * energyFun u x * energyFun v x)
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  have hcont : Continuous (fun x ↦ energyFun u x * energyFun v x) :=
    (continuous_energyFun u).mul (continuous_energyFun v)
  have hbdd : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) Real.pi),
      ‖energyFun u x * energyFun v x‖ ≤
        ‖SturmLiouville.energyRepL Real.pi_pos α α u‖ *
        ‖SturmLiouville.energyRepL Real.pi_pos α α v‖ :=
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by
        simpa only [energyFun_apply, Real.norm_eq_abs] using
          (SturmLiouville.energyRepL Real.pi_pos α α u).norm_coe_le_norm
            (projIcc 0 Real.pi Real.pi_pos.le x))
        (by
        simpa only [energyFun_apply, Real.norm_eq_abs] using
          (SturmLiouville.energyRepL Real.pi_pos α α v).norm_coe_le_norm
            (projIcc 0 Real.pi Real.pi_pos.le x))
        (abs_nonneg _) (norm_nonneg _)
  exact (((Lp.memLp q).integrable one_le_two).bdd_mul
    hcont.aestronglyMeasurable hbdd).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)

private lemma memLp_energyFun_mul {α : ℝ}
    (u v : SturmLiouville.EnergySpace Real.pi_pos α α) :
    MemLp (fun x ↦ energyFun u x * energyFun v x) 2
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  have hcont : Continuous (fun x ↦ energyFun u x * energyFun v x) :=
    (continuous_energyFun u).mul (continuous_energyFun v)
  refine MemLp.of_bound hcont.aestronglyMeasurable
    (‖SturmLiouville.energyRepL Real.pi_pos α α u‖ *
      ‖SturmLiouville.energyRepL Real.pi_pos α α v‖) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (by
    simpa only [energyFun_apply, Real.norm_eq_abs] using
      (SturmLiouville.energyRepL Real.pi_pos α α u).norm_coe_le_norm
        (projIcc 0 Real.pi Real.pi_pos.le x))
    (by
    simpa only [energyFun_apply, Real.norm_eq_abs] using
      (SturmLiouville.energyRepL Real.pi_pos α α v).norm_coe_le_norm
        (projIcc 0 Real.pi Real.pi_pos.le x))
    (abs_nonneg _) (norm_nonneg _)

private lemma integral_l2_mul_energyFun_tendsto_of_weak {α : ℝ}
    {q : ℕ → SturmLiouville.IntervalL2 0 Real.pi}
    {qHat : SturmLiouville.IntervalL2 0 Real.pi}
    (hq_weak : Tendsto (fun j ↦ toWeakSpace ℝ (SturmLiouville.IntervalL2 0 Real.pi) (q j))
      atTop (𝓝 (toWeakSpace ℝ (SturmLiouville.IntervalL2 0 Real.pi) qHat)))
    (u v : SturmLiouville.EnergySpace Real.pi_pos α α) :
    Tendsto (fun j ↦ ∫ x in Ioo (0 : ℝ) Real.pi, q j x * energyFun u x * energyFun v x)
      atTop (𝓝 (∫ x in Ioo (0 : ℝ) Real.pi, qHat x * energyFun u x * energyFun v x)) := by
  have hmem := memLp_energyFun_mul u v
  let F : SturmLiouville.IntervalL2 0 Real.pi :=
    hmem.toLp (fun x ↦ energyFun u x * energyFun v x)
  have hdual :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hq_weak
      (InnerProductSpace.toDual ℝ (SturmLiouville.IntervalL2 0 Real.pi) F)
  have heval : ∀ p : SturmLiouville.IntervalL2 0 Real.pi,
      (InnerProductSpace.toDual ℝ (SturmLiouville.IntervalL2 0 Real.pi) F) p =
        ∫ x in Ioo (0 : ℝ) Real.pi, p x * energyFun u x * energyFun v x := fun p ↦ by
    rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    dsimp only [F] at hx ⊢
    rw [hx, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  simpa only [heval] using hdual

private lemma integral_l2_mul_energyFun_sub_tendsto_zero {α : ℝ}
    {q : ℕ → SturmLiouville.IntervalL2 0 Real.pi} {R : ℝ} (hq_bdd : ∀ j, ‖q j‖ ≤ R)
    {u : ℕ → SturmLiouville.EnergySpace Real.pi_pos α α}
    {uStar : SturmLiouville.EnergySpace Real.pi_pos α α}
    (hu_lim : Tendsto u atTop (𝓝 uStar))
    (v : SturmLiouville.EnergySpace Real.pi_pos α α) :
    Tendsto
      (fun j ↦ ∫ x in Ioo (0 : ℝ) Real.pi, q j x * energyFun (u j - uStar) x * energyFun v x)
      atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  let cVol : ℝ := (volume (Ioo (0 : ℝ) Real.pi) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal
  let Mv : ℝ := ‖SturmLiouville.energyRepL Real.pi_pos α α v‖
  let repDiff : ℕ → ℝ := fun j ↦ ‖SturmLiouville.energyRepL Real.pi_pos α α (u j - uStar)‖
  have hrep_lim : Tendsto repDiff atTop (𝓝 0) := by
    have hsub : Tendsto (fun j ↦ u j - uStar) atTop (𝓝 0) := by
      simpa only [sub_self] using hu_lim.sub (tendsto_const_nhds (x := uStar))
    have hrep :=
      ((SturmLiouville.energyRepL Real.pi_pos α α).continuous.tendsto 0).comp hsub
    simpa only [Function.comp_def, map_zero, norm_zero, repDiff] using hrep.norm
  have hcVol_nn : 0 ≤ cVol := ENNReal.toReal_nonneg
  have hMv_nn : 0 ≤ Mv := norm_nonneg _
  have hmul_lim : Tendsto (fun j ↦ repDiff j * Mv * (R * cVol)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hrep_lim.mul_const Mv).mul_const (R * cVol)
  refine squeeze_zero_norm (fun j ↦ ?_) hmul_lim
  have hq_int : ∫ x in Ioo (0 : ℝ) Real.pi, |q j x| ≤ R * cVol := by
    have h := Lp.integral_norm_le_mul_norm (q j)
    simp only [Measure.restrict_apply_univ, Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hq_bdd j) hcVol_nn).trans_eq (mul_comm cVol R))
  have hint_le :
      |∫ x in Ioo (0 : ℝ) Real.pi, q j x * energyFun (u j - uStar) x * energyFun v x| ≤
        ∫ x in Ioo (0 : ℝ) Real.pi, (repDiff j * Mv) * |q j x| := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (integrable_l2_mul_energyFun_prod (q j) (u j - uStar) v).abs
      (((Lp.memLp (q j)).integrable one_le_two).abs.const_mul (repDiff j * Mv))
      (Eventually.of_forall fun x ↦ ?_))
    dsimp only
    rw [abs_mul, abs_mul]
    have hu_pt : |energyFun (u j - uStar) x| ≤ repDiff j := by
      simpa only [energyFun_apply, Real.norm_eq_abs] using
        (SturmLiouville.energyRepL Real.pi_pos α α (u j - uStar)).norm_coe_le_norm
          (projIcc 0 Real.pi Real.pi_pos.le x)
    have hv_pt : |energyFun v x| ≤ Mv := by
      simpa only [energyFun_apply, Real.norm_eq_abs] using
        (SturmLiouville.energyRepL Real.pi_pos α α v).norm_coe_le_norm
          (projIcc 0 Real.pi Real.pi_pos.le x)
    calc |q j x| * |energyFun (u j - uStar) x| * |energyFun v x|
        ≤ |q j x| * repDiff j * Mv := by gcongr
      _ = repDiff j * Mv * |q j x| := by ring
  rw [Real.norm_eq_abs]
  calc |∫ x in Ioo (0 : ℝ) Real.pi, q j x * energyFun (u j - uStar) x * energyFun v x|
      ≤ ∫ x in Ioo (0 : ℝ) Real.pi, (repDiff j * Mv) * |q j x| := hint_le
    _ = repDiff j * Mv * ∫ x in Ioo (0 : ℝ) Real.pi, |q j x| := integral_const_mul _ _
    _ ≤ repDiff j * Mv * (R * cVol) :=
        mul_le_mul_of_nonneg_left hq_int (mul_nonneg (norm_nonneg _) hMv_nn)

private lemma slBilinForm_tendsto_of_weak_of_energy_tendsto {α : ℝ}
    {q : ℕ → SturmLiouville.IntervalL2 0 Real.pi}
    {qHat : SturmLiouville.IntervalL2 0 Real.pi} {R : ℝ}
    (hq_bdd : ∀ j, ‖q j‖ ≤ R)
    (hq_weak : Tendsto (fun j ↦ toWeakSpace ℝ (SturmLiouville.IntervalL2 0 Real.pi) (q j))
      atTop (𝓝 (toWeakSpace ℝ (SturmLiouville.IntervalL2 0 Real.pi) qHat)))
    {u : ℕ → SturmLiouville.EnergySpace Real.pi_pos α α}
    {uStar : SturmLiouville.EnergySpace Real.pi_pos α α}
    (hu_lim : Tendsto u atTop (𝓝 uStar))
    (v : SturmLiouville.EnergySpace Real.pi_pos α α) :
    Tendsto (fun j ↦ SturmLiouville.slBilinForm Real.pi_pos α α (q j) (u j) v)
      atTop (𝓝 (SturmLiouville.slBilinForm Real.pi_pos α α qHat uStar v)) := by
  let gradL := TauCeti.W1p.gradientL (mu := volume)
    (Omega := SturmLiouville.IntervalDomain 0 Real.pi) (p := 2)
  have hu1_lim : Tendsto (fun j ↦ (u j : SturmLiouville.IntervalH1 0 Real.pi)) atTop
      (𝓝 (uStar : SturmLiouville.IntervalH1 0 Real.pi)) :=
    (continuous_subtype_val.tendsto uStar).comp hu_lim
  have hgrad_lim : Tendsto
      (fun j ↦ ⟪TauCeti.W1p.gradient (u j : SturmLiouville.IntervalH1 0 Real.pi),
        TauCeti.W1p.gradient (v : SturmLiouville.IntervalH1 0 Real.pi)⟫_ℝ)
      atTop
      (𝓝 ⟪TauCeti.W1p.gradient (uStar : SturmLiouville.IntervalH1 0 Real.pi),
        TauCeti.W1p.gradient (v : SturmLiouville.IntervalH1 0 Real.pi)⟫_ℝ) := by
    have hgu : Tendsto (fun j ↦ gradL (u j : SturmLiouville.IntervalH1 0 Real.pi)) atTop
        (𝓝 (gradL (uStar : SturmLiouville.IntervalH1 0 Real.pi))) :=
      (gradL.continuous.tendsto (uStar : SturmLiouville.IntervalH1 0 Real.pi)).comp hu1_lim
    have hgv : Tendsto (fun _ : ℕ ↦ gradL (v : SturmLiouville.IntervalH1 0 Real.pi)) atTop
        (𝓝 (gradL (v : SturmLiouville.IntervalH1 0 Real.pi))) := tendsto_const_nhds
    simpa only [gradL, TauCeti.W1p.gradientL_apply] using hgu.inner (𝕜 := ℝ) hgv
  have hbdry_lim : Tendsto
      (fun j ↦ SturmLiouville.boundaryPairing Real.pi_pos α α
        (u j : SturmLiouville.IntervalH1 0 Real.pi)
        (v : SturmLiouville.IntervalH1 0 Real.pi))
      atTop
      (𝓝 (SturmLiouville.boundaryPairing Real.pi_pos α α
        (uStar : SturmLiouville.IntervalH1 0 Real.pi)
        (v : SturmLiouville.IntervalH1 0 Real.pi))) :=
    (((SturmLiouville.boundaryPairing Real.pi_pos α α).flip
      (v : SturmLiouville.IntervalH1 0 Real.pi)).continuous.tendsto _).comp hu1_lim
  have hsub_lim := integral_l2_mul_energyFun_sub_tendsto_zero hq_bdd hu_lim v
  have hweak_lim := integral_l2_mul_energyFun_tendsto_of_weak hq_weak uStar v
  have hpot_lim : Tendsto
      (fun j ↦ ∫ x in Ioo (0 : ℝ) Real.pi,
        q j x * energyFun (u j) x * energyFun v x)
      atTop
      (𝓝 (∫ x in Ioo (0 : ℝ) Real.pi, qHat x * energyFun uStar x * energyFun v x)) := by
    have hsplit : ∀ j,
        (∫ x in Ioo (0 : ℝ) Real.pi, q j x * energyFun (u j) x * energyFun v x) =
          (∫ x in Ioo (0 : ℝ) Real.pi, q j x * energyFun (u j - uStar) x * energyFun v x) +
          (∫ x in Ioo (0 : ℝ) Real.pi, q j x * energyFun uStar x * energyFun v x) := fun j ↦ by
      rw [← integral_add (integrable_l2_mul_energyFun_prod (q j) (u j - uStar) v)
        (integrable_l2_mul_energyFun_prod (q j) uStar v)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [energyFun_sub]
      ring
    simpa only [hsplit, zero_add] using hsub_lim.add hweak_lim
  have hsum_lim := (hgrad_lim.add hbdry_lim).add hpot_lim
  refine hsum_lim.congr' (Eventually.of_forall fun j ↦ ?_) |>.trans_eq (congrArg 𝓝 ?_)
  · simp only [SturmLiouville.slBilinForm_apply, energyFun_apply, SturmLiouville.energyRepL_apply]
  · simp only [SturmLiouville.slBilinForm_apply, energyFun_apply, SturmLiouville.energyRepL_apply]

private lemma exists_eigval_index_of_slBilinForm_eq {α : ℝ}
    (qHat : SturmLiouville.IntervalL2 0 Real.pi) (lamStar : ℝ)
    (uStar : SturmLiouville.EnergySpace Real.pi_pos α α)
    (hu_norm : ‖SturmLiouville.energyValL Real.pi_pos α α uStar‖ = 1)
    (heig : ∀ v : SturmLiouville.EnergySpace Real.pi_pos α α,
      SturmLiouville.slBilinForm Real.pi_pos α α qHat uStar v =
        lamStar * ⟪SturmLiouville.energyValL Real.pi_pos α α uStar,
          SturmLiouville.energyValL Real.pi_pos α α v⟫_ℝ) :
    ∃ (i : ℕ) (c : ℝ), c ≠ 0 ∧
      lamStar = SturmLiouville.eigval Real.pi_pos α α qHat i ∧
      uStar = c • SturmLiouville.eigvec Real.pi_pos α α qHat i ∧
      SturmLiouville.HasExactRoots (energyFun uStar) 0 Real.pi i := by
  let b := SturmLiouville.eigenBasis Real.pi_pos α α qHat
  let valU := SturmLiouville.energyValL Real.pi_pos α α uStar
  have hex_nz : ∃ i : ℕ, ⟪b i, valU⟫_ℝ ≠ 0 := by
    by_contra! hzero
    have hrepr : b.repr valU = 0 := by
      ext i
      rw [b.repr_apply_apply, hzero i, lp.coeFn_zero, Pi.zero_apply]
    have hnorm0 : ‖valU‖ = 0 := by
      rw [← b.repr.norm_map valU, hrepr, norm_zero]
    exact one_ne_zero (hu_norm.symm.trans hnorm0)
  obtain ⟨i, hi_ne⟩ := hex_nz
  let e_i := SturmLiouville.eigvec Real.pi_pos α α qHat i
  have hi_inner : ⟪SturmLiouville.energyValL Real.pi_pos α α e_i, valU⟫_ℝ ≠ 0 := by
    rwa [← SturmLiouville.eigenBasis_apply]
  have hlam : lamStar = SturmLiouville.eigval Real.pi_pos α α qHat i := by
    have h1 := heig e_i
    have h2 := SturmLiouville.slBilinForm_eigvec Real.pi_pos α α qHat i uStar
    rw [SturmLiouville.slBilinForm_symm Real.pi_pos α α qHat uStar e_i] at h1
    rw [real_inner_comm] at h1
    exact mul_right_cancel₀ hi_inner (h1.symm.trans h2)
  obtain ⟨c, hc⟩ := SturmLiouville.eigvec_eq_smul_of_slBilinForm_eq Real.pi_pos α α qHat i uStar
    (fun v ↦ by rw [← hlam]; exact heig v)
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc, hc0, zero_smul, map_zero, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  have hosc := SturmLiouville.sturm_oscillation Real.pi_pos α α qHat i
  have hfun_eq : (fun x ↦ c * SturmLiouville.energyRepL Real.pi_pos α α e_i
      (projIcc 0 Real.pi Real.pi_pos.le x)) = energyFun uStar := by
    ext x
    rw [hc, energyFun_smul, energyFun_apply]
  have hroots : SturmLiouville.HasExactRoots (energyFun uStar) 0 Real.pi i := by
    rw [← hfun_eq]
    exact hosc.const_mul hc_ne
  exact ⟨i, c, hc_ne, hlam, hc, hroots⟩

end WeakLimitAndSpectralIdentification

section SimpleRootsAndRootBound

private lemma exists_hasDerivAt_ne_zero_of_eigenpair {α : ℝ}
    (qHat : SturmLiouville.IntervalL2 0 Real.pi) (lamStar : ℝ)
    (uStar : SturmLiouville.EnergySpace Real.pi_pos α α) (hu_ne : uStar ≠ 0)
    (heig : ∀ v : SturmLiouville.EnergySpace Real.pi_pos α α,
      SturmLiouville.slBilinForm Real.pi_pos α α qHat uStar v =
        lamStar * ⟪SturmLiouville.energyValL Real.pi_pos α α uStar,
          SturmLiouville.energyValL Real.pi_pos α α v⟫_ℝ) :
    ∀ r ∈ Ioo (0 : ℝ) Real.pi, energyFun uStar r = 0 →
      ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (energyFun uStar) d r := by
  obtain ⟨w, hw_lo, hw_pde, -, -⟩ :=
    SturmLiouville.exists_wkp_two_of_slBilinForm_eq Real.pi_pos α α qHat
      (lamStar • SturmLiouville.energyValL Real.pi_pos α α uStar) uStar
      (fun v ↦ by rw [real_inner_smul_left]; exact heig v)
  have h_ode_pde : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) Real.pi),
      -(TauCeti.Wkp.iteratedGradient 1 w x 1) + qHat x * TauCeti.Wkp.value 2 w x =
        lamStar * TauCeti.Wkp.value 2 w x := by
    filter_upwards [hw_pde, Lp.coeFn_smul lamStar
      (SturmLiouville.energyValL Real.pi_pos α α uStar)] with x hpde hsmul
    rw [hpde, hsmul, Pi.smul_apply, smul_eq_mul, ← TauCeti.Wkp.value_lowerOrder_one, hw_lo,
      SturmLiouville.energyValL_apply]
  have hq_int : IntegrableOn qHat (Ioo (0 : ℝ) Real.pi) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
      Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
    exact (Lp.memLp qHat).integrable one_le_two
  let u' : ℝ → ℝ := fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
    (projIcc 0 Real.pi Real.pi_pos.le t)
  have hfun : (fun t ↦ TauCeti.W1p.intervalRepresentativeL Real.pi_pos
      (TauCeti.Wkp.lowerOrder 1 w) (projIcc 0 Real.pi Real.pi_pos.le t)) = energyFun uStar := by
    ext t
    rw [hw_lo, energyFun_apply, SturmLiouville.energyRepL_apply]
  have hsol : SturmLiouville.IsSlOdeSolOn qHat lamStar (energyFun uStar) u' 0 Real.pi := by
    have hraw := SturmLiouville.isSlOdeSolOn_of_wkp_two Real.pi_pos hq_int w h_ode_pde
    rwa [hfun] at hraw
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ := exists_mem_Ioo_energyFun_ne_zero hu_ne
  have hsq₀ : energyFun uStar t₀ ^ 2 + u' t₀ ^ 2 ≠ 0 := fun h0 ↦
    ht₀_ne (by nlinarith [sq_nonneg (energyFun uStar t₀), sq_nonneg (u' t₀)])
  have hsq_all : ∀ t ∈ Icc (0 : ℝ) Real.pi, energyFun uStar t ^ 2 + u' t ^ 2 ≠ 0 :=
    SturmLiouville.sq_add_sq_ne_zero_of_isSlOdeSolOn Real.pi_pos.le hsol
      (Ioo_subset_Icc_self ht₀_mem) hsq₀
  intro r hr_mem hr_zero
  have hd := TauCeti.Wkp.hasDerivAt_intervalRepresentativeL Real.pi_pos w hr_mem
  rw [hfun] at hd
  have hne_pt := hsq_all r (Ioo_subset_Icc_self hr_mem)
  have hur_ne : u' r ≠ 0 := fun h0 ↦ hne_pt (by rw [hr_zero, h0]; norm_num)
  have hu'r : TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
      ⟨r, Ioo_subset_Icc_self hr_mem⟩ = u' r := by
    simp only [u', projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self hr_mem)]
  rw [hu'r] at hd
  exact ⟨u' r, hur_ne, hd⟩

private lemma exists_interval_sign_change_of_simple_root {f : ℝ → ℝ} {s : Finset ℝ}
    {r d : ℝ} (hr_Ioo : r ∈ Ioo (0 : ℝ) Real.pi) (hf_r : f r = 0)
    (hd_ne : d ≠ 0) (hd : HasDerivAt f d r) :
    ∃ η > 0, Icc (r - η) (r + η) ⊆ Ioo (0 : ℝ) Real.pi ∧
      (∀ y ∈ s, y ≠ r → η < |y - r| / 2) ∧ f (r - η) * f (r + η) < 0 := by
  have hslope : Tendsto (slope f r) (𝓝[≠] r) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp hd
  have hmem : {z : ℝ | 0 < d * z} ∈ 𝓝 d :=
    (isOpen_Ioi.preimage (continuous_const.mul continuous_id)).mem_nhds
      (by simp only [mem_preimage, mem_Ioi]; exact mul_self_pos.mpr hd_ne)
  have hev : ∀ᶠ t in 𝓝[≠] r, 0 < d * slope f r t := hslope.eventually hmem
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hr_Ioo)
  have hsep : ∃ δ_sep > 0, ∀ y ∈ s, y ≠ r → δ_sep ≤ |y - r| / 2 := by
    by_cases hne : (s.erase r).Nonempty
    · refine ⟨(s.erase r).inf' hne (fun y ↦ |y - r| / 2), ?_, fun y hy hyr ↦ ?_⟩
      · change 0 < (s.erase r).inf' hne (fun y ↦ |y - r| / 2)
        rw [Finset.lt_inf'_iff]
        intro y hy
        have hy_ne : y ≠ r := (Finset.mem_erase.mp hy).1
        exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hy_ne))
      · exact Finset.inf'_le (fun y ↦ |y - r| / 2) (Finset.mem_erase.mpr ⟨hyr, hy⟩)
    · refine ⟨1, one_pos, fun y hy hyr ↦ ?_⟩
      exact False.elim (hne ⟨y, Finset.mem_erase.mpr ⟨hyr, hy⟩⟩)
  obtain ⟨δ_sep, hδ_sep_pos, hδ_sep⟩ := hsep
  let η : ℝ := min (min δ₁ δ₀) δ_sep / 2
  have hmin_pos : 0 < min (min δ₁ δ₀) δ_sep := lt_min (lt_min hδ₁_pos hδ₀_pos) hδ_sep_pos
  have hη_pos : 0 < η := half_pos hmin_pos
  have hη_lt_min : η < min (min δ₁ δ₀) δ_sep := half_lt_self hmin_pos
  have hη_lt_δ₁ : η < δ₁ :=
    lt_of_lt_of_le hη_lt_min (le_trans (min_le_left _ _) (min_le_left _ _))
  have hη_lt_δ₀ : η < δ₀ :=
    lt_of_lt_of_le hη_lt_min (le_trans (min_le_left _ _) (min_le_right _ _))
  have hη_lt_sep : η < δ_sep := lt_of_lt_of_le hη_lt_min (min_le_right _ _)
  have hL : d * f (r - η) < 0 := by
    have hpt : 0 < d * slope f r (r - η) := hδ₁ ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, show r - η - r = -η by ring, abs_neg, abs_of_pos hη_pos]
      exact hη_lt_δ₁), mem_compl_singleton_iff.mpr (by linarith)⟩
    rw [slope_def_field, hf_r, sub_zero, show r - η - r = -η by ring] at hpt
    have hmul : 0 < η * (d * (f (r - η) / -η)) := mul_pos hη_pos hpt
    have heq : η * (d * (f (r - η) / -η)) = -(d * f (r - η)) := by
      field_simp [hη_pos.ne']
    linarith
  have hR : 0 < d * f (r + η) := by
    have hpt : 0 < d * slope f r (r + η) := hδ₁ ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, show r + η - r = η by ring, abs_of_pos hη_pos]
      exact hη_lt_δ₁), mem_compl_singleton_iff.mpr (by linarith)⟩
    rw [slope_def_field, hf_r, sub_zero, show r + η - r = η by ring] at hpt
    have hmul : 0 < η * (d * (f (r + η) / η)) := mul_pos hη_pos hpt
    have heq : η * (d * (f (r + η) / η)) = d * f (r + η) := by
      field_simp [hη_pos.ne']
    linarith
  have hprod : f (r - η) * f (r + η) < 0 := by
    have hmul : d ^ 2 * (f (r - η) * f (r + η)) < 0 := by
      nlinarith [mul_neg_of_neg_of_pos hL hR]
    nlinarith [sq_pos_of_ne_zero hd_ne]
  refine ⟨η, hη_pos, fun x hx ↦ hδ₀ (Metric.mem_ball.mpr ?_), fun y hy hyr ↦ ?_, hprod⟩
  · rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · exact lt_of_lt_of_le hη_lt_sep (hδ_sep y hy hyr)

private lemma root_count_le_of_tendsto_simple_roots {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {i m : ℕ}
    (hf_roots : SturmLiouville.HasExactRoots f 0 Real.pi i)
    (hf_simple : ∀ r ∈ Ioo (0 : ℝ) Real.pi, f r = 0 → ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt f d r)
    (hg_cont : ∀ j, Continuous (g j))
    (hg_lim : ∀ x : ℝ, Tendsto (fun j ↦ g j x) atTop (𝓝 (f x)))
    (hg_roots : ∀ j, SturmLiouville.HasExactRoots (g j) 0 Real.pi m) :
    i ≤ m := by
  classical
  obtain ⟨s, hs_eq, hs_card⟩ := hf_roots
  have h_ex : ∀ r : ℝ, ∃ η : ℝ, r ∈ s →
      0 < η ∧ Icc (r - η) (r + η) ⊆ Ioo (0 : ℝ) Real.pi ∧
        (∀ y ∈ s, y ≠ r → η < |y - r| / 2) ∧ f (r - η) * f (r + η) < 0 := fun r ↦ by
    by_cases hr : r ∈ s
    · have hr_set : r ∈ {x ∈ Ioo (0 : ℝ) Real.pi | f x = 0} := by
        rw [← hs_eq]
        exact hr
      obtain ⟨d, hd_ne, hd⟩ := hf_simple r hr_set.1 hr_set.2
      obtain ⟨η, hη_pos, hη_sub, hη_sep, hη_prod⟩ :=
        exists_interval_sign_change_of_simple_root (s := s) hr_set.1 hr_set.2 hd_ne hd
      exact ⟨η, fun _ ↦ ⟨hη_pos, hη_sub, hη_sep, hη_prod⟩⟩
    · exact ⟨1, fun h ↦ (hr h).elim⟩
  choose η hη using h_ex
  have hev_pair : ∀ r ∈ s, ∀ᶠ j in atTop,
      0 < f (r - η r) * g j (r - η r) ∧ 0 < f (r + η r) * g j (r + η r) := fun r hr ↦ by
    have hprod := (hη r hr).2.2.2
    have hfL_ne : f (r - η r) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hprod; exact lt_irrefl 0 hprod
    have hfR_ne : f (r + η r) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hprod; exact lt_irrefl 0 hprod
    have hL_lim : Tendsto (fun j ↦ f (r - η r) * g j (r - η r)) atTop
        (𝓝 (f (r - η r) * f (r - η r))) :=
      tendsto_const_nhds.mul (hg_lim (r - η r))
    have hR_lim : Tendsto (fun j ↦ f (r + η r) * g j (r + η r)) atTop
        (𝓝 (f (r + η r) * f (r + η r))) :=
      tendsto_const_nhds.mul (hg_lim (r + η r))
    exact (hL_lim.eventually (Ioi_mem_nhds (mul_self_pos.mpr hfL_ne))).and
      (hR_lim.eventually (Ioi_mem_nhds (mul_self_pos.mpr hfR_ne)))
  obtain ⟨j, hj⟩ := (Filter.eventually_all_finset s).mpr hev_pair |>.exists
  have hroots_in : ∀ r ∈ s, ∃ z ∈ Icc (r - η r) (r + η r), g j z = 0 := fun r hr ↦ by
    obtain ⟨hη_pos, _, _, hprod_f⟩ := hη r hr
    obtain ⟨hL_pos, hR_pos⟩ := hj r hr
    have hprod_g : g j (r - η r) * g j (r + η r) < 0 := by
      have h1 : 0 < (f (r - η r) * g j (r - η r)) * (f (r + η r) * g j (r + η r)) :=
        mul_pos hL_pos hR_pos
      nlinarith
    have hle : r - η r ≤ r + η r := by linarith
    rcases mul_neg_iff.mp hprod_g with ⟨hgL_pos, hgR_neg⟩ | ⟨hgL_neg, hgR_pos⟩
    · exact intermediate_value_Icc' hle (hg_cont j).continuousOn ⟨hgR_neg.le, hgL_pos.le⟩
    · exact intermediate_value_Icc hle (hg_cont j).continuousOn ⟨hgL_neg.le, hgR_pos.le⟩
  choose z hz_mem hz_zero using fun r (hr : r ∈ s) ↦ hroots_in r hr
  have hz_inj : Set.InjOn (fun r ↦ if hr : r ∈ s then z r hr else 0) (s : Set ℝ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hr₁' : r₁ ∈ s := hr₁
    have hr₂' : r₂ ∈ s := hr₂
    simp only [hr₁', ↓reduceDIte, hr₂'] at heq
    by_contra hne
    have h1 := hz_mem r₁ hr₁'
    have h2 := hz_mem r₂ hr₂'
    have hd1 : |z r₁ hr₁' - r₁| ≤ η r₁ := abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hd2 : |z r₂ hr₂' - r₂| ≤ η r₂ := abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have hsep1 := (hη r₁ hr₁').2.2.1 r₂ hr₂' (Ne.symm hne)
    have hsep2 := (hη r₂ hr₂').2.2.1 r₁ hr₁' hne
    rw [← heq] at hd2
    have htri := abs_sub_le r₂ (z r₁ hr₁') r₁
    rw [abs_sub_comm (z r₁ hr₁') r₂] at hd2
    rw [abs_sub_comm r₁ r₂] at hsep2
    linarith
  obtain ⟨sj, hsj_eq, hsj_card⟩ := hg_roots j
  let zMap : ℝ → ℝ := fun r ↦ if hr : r ∈ s then z r hr else 0
  have hsub : s.image zMap ⊆ sj := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
    have hw_mem : zMap r ∈ (sj : Set ℝ) := by
      rw [hsj_eq]
      simp only [zMap, hr, ↓reduceDIte]
      exact ⟨(hη r hr).2.1 (hz_mem r hr), hz_zero r hr⟩
    exact Finset.mem_coe.mp hw_mem
  have hcard : (s.image zMap).card ≤ sj.card := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hz_inj, hs_card, hsj_card] at hcard
  exact hcard

end SimpleRootsAndRootBound

section MainTheorem

private lemma exists_subseq_spectral_limit (α : ℝ)
    (q : ℕ → SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) {R μ lam : ℝ}
    (hq_bdd : ∀ j, ‖q j‖ ≤ R)
    (hlam_bdd : ∀ m < k, ∀ j, μ ≤ slEigval α (q j) (m + 1) ∧ slEigval α (q j) (m + 1) ≤ lam) :
    ∀ N ≤ k, ∃ (φ : ℕ → ℕ) (lamLim : ℕ → ℝ)
      (uLim : ℕ → SturmLiouville.EnergySpace Real.pi_pos α α),
      StrictMono φ ∧
      ∀ m < N,
        Tendsto (fun j ↦ slEigval α (q (φ j)) (m + 1)) atTop (𝓝 (lamLim m)) ∧
        Tendsto (fun j ↦ slEigvec α (q (φ j)) (m + 1)) atTop (𝓝 (uLim m)) := by
  intro N
  induction N with
  | zero =>
    intro _
    exact ⟨id, fun _ ↦ 0, fun _ ↦ 0, strictMono_id, fun m hm ↦ False.elim (Nat.not_lt_zero m hm)⟩
  | succ N ih =>
    intro hNk
    obtain ⟨φ, lamLim, uLim, hφ, hlim_prev⟩ := ih (Nat.le_of_succ_le hNk)
    have hN_lt : N < k := hNk
    have hlam_Icc : ∀ j, slEigval α (q (φ j)) (N + 1) ∈ Icc μ lam := fun j ↦
      hlam_bdd N hN_lt (φ j)
    obtain ⟨lam_N, -, ψ₁, hψ₁, hlim_lam_N⟩ := isCompact_Icc.isSeqCompact hlam_Icc
    let q₂ : ℕ → SturmLiouville.IntervalL2 0 Real.pi := fun j ↦ q (φ (ψ₁ j))
    let Λ : ℝ := max |μ| |lam|
    have hq₂_bdd : ∀ j, ‖q₂ j‖ ≤ R := fun j ↦ hq_bdd (φ (ψ₁ j))
    have hlam₂_bdd : ∀ j, |slEigval α (q₂ j) (N + 1)| ≤ Λ := fun j ↦ by
      have hmem := hlam_bdd N hN_lt (φ (ψ₁ j))
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le μ, le_max_left |μ| |lam|],
        by linarith [le_abs_self lam, le_max_right |μ| |lam|]⟩
    obtain ⟨C, _, hC⟩ := prop2_eigenfunction_wkp_two_le α q₂ (N + 1) hq₂_bdd hlam₂_bdd
    let T := TauCeti.Wkp.lowerOrderL (mu := volume)
      (Omega := SturmLiouville.IntervalDomain 0 Real.pi) (p := (2 : ℝ≥0∞)) 1
    have hT_comp : IsCompactOperator T :=
      TauCeti.Wkp.isCompactOperator_lowerOrderL_interval ENNReal.ofNat_ne_top Real.pi_pos 1
    have hK : IsCompact (closure (T '' Metric.closedBall 0 C)) :=
      hT_comp.isCompact_closure_image_closedBall C
    have hu_in_K : ∀ j, (slEigvec α (q₂ j) (N + 1) : SturmLiouville.IntervalH1 0 Real.pi) ∈
        closure (T '' Metric.closedBall 0 C) := fun j ↦ by
      refine subset_closure ⟨slEigvecWkp α (q₂ j) (N + 1),
        mem_closedBall_zero_iff.mpr (hC j), ?_⟩
      dsimp only [T]
      rw [TauCeti.Wkp.lowerOrderL_apply]
      exact lowerOrder_slEigvecWkp α (q₂ j) (N + 1)
    obtain ⟨uH_N, -, ψ₂, hψ₂, hlim_uH_N⟩ := hK.isSeqCompact hu_in_K
    have huH_mem : uH_N ∈ SturmLiouville.energySubmodule Real.pi_pos α α :=
      (SturmLiouville.isClosed_energySubmodule Real.pi_pos α α).mem_of_tendsto hlim_uH_N
        (Eventually.of_forall fun j ↦ (slEigvec α (q₂ (ψ₂ j)) (N + 1)).2)
    let u_N : SturmLiouville.EnergySpace Real.pi_pos α α := ⟨uH_N, huH_mem⟩
    have hlim_u_N : Tendsto (fun j ↦ slEigvec α (q₂ (ψ₂ j)) (N + 1)) atTop (𝓝 u_N) :=
      tendsto_subtype_rng.mpr hlim_uH_N
    let φ' : ℕ → ℕ := fun j ↦ φ (ψ₁ (ψ₂ j))
    let lamLim' : ℕ → ℝ := fun m ↦ if m = N then lam_N else lamLim m
    let uLim' : ℕ → SturmLiouville.EnergySpace Real.pi_pos α α :=
      fun m ↦ if m = N then u_N else uLim m
    refine ⟨φ', lamLim', uLim', hφ.comp (hψ₁.comp hψ₂), fun m hm ↦ ?_⟩
    by_cases hmN : m = N
    · subst hmN
      simp only [lamLim', uLim', ↓reduceIte]
      exact ⟨hlim_lam_N.comp hψ₂.tendsto_atTop, hlim_u_N⟩
    · have hm_lt : m < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hmN
      simp only [lamLim', uLim', hmN, ↓reduceIte]
      exact ⟨(hlim_prev m hm_lt).1.comp (hψ₁.comp hψ₂).tendsto_atTop,
        (hlim_prev m hm_lt).2.comp (hψ₁.comp hψ₂).tendsto_atTop⟩

/-- For every boundary parameter `α : ℝ`, target potential `q₀ ∈ L²(0, π)`, eigenvalue index
`k ≥ 1`, and target eigenvalue `lam : ℝ`, the inverse spectral optimization problem `P(k)` admits
at least one minimizer `qHat ∈ L²(0, π)`. -/
theorem thm1_part1 (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    ∃ qHat : SturmLiouville.IntervalL2 0 Real.pi, IsInverseSpectralMin α q₀ k lam qHat := by
  let Q : SturmLiouville.IntervalL2 0 Real.pi → ℝ := fun q ↦ ‖q₀ - q‖ ^ 2
  let S : Set (SturmLiouville.IntervalL2 0 Real.pi) := spectralLevelSet α k lam
  have hS_ne : S.Nonempty := nonempty_spectralLevelSet α k lam
  let m₀ : ℝ := sInf (Q '' S)
  have hm₀_bdd : BddBelow (Q '' S) := ⟨0, by rintro _ ⟨q, _, rfl⟩; exact sq_nonneg _⟩
  have hex_min : ∀ j : ℕ, ∃ q ∈ S, Q q < m₀ + 1 / ((j : ℝ) + 1) := fun j ↦ by
    by_contra! hge
    have hle : m₀ + 1 / ((j : ℝ) + 1) ≤ m₀ := le_csInf (hS_ne.image Q) (by
      rintro _ ⟨q, hq, rfl⟩
      exact hge q hq)
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  choose q₀seq hq₀_mem hq₀_lt using hex_min
  have hQ_lim : Tendsto (fun j ↦ Q (q₀seq j)) atTop (𝓝 m₀) := by
    have hm₀_le : ∀ j, m₀ ≤ Q (q₀seq j) := fun j ↦ csInf_le hm₀_bdd ⟨q₀seq j, hq₀_mem j, rfl⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hm₀_le
      (fun j ↦ (hq₀_lt j).le)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := m₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
  let R : ℝ := ‖q₀‖ + Real.sqrt (m₀ + 1)
  have hq₀_bdd : ∀ j, ‖q₀seq j‖ ≤ R := fun j ↦ by
    have hlt1 : ‖q₀ - q₀seq j‖ ^ 2 ≤ m₀ + 1 := by
      have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
      exact (hq₀_lt j).le.trans (by linarith)
    have hnorm_sub : ‖q₀ - q₀seq j‖ ≤ Real.sqrt (m₀ + 1) := Real.le_sqrt_of_sq_le hlt1
    calc ‖q₀seq j‖ = ‖q₀ - (q₀ - q₀seq j)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖q₀‖ + ‖q₀ - q₀seq j‖ := norm_sub_le _ _
      _ ≤ ‖q₀‖ + Real.sqrt (m₀ + 1) := add_le_add le_rfl hnorm_sub
  obtain ⟨qHat, -, φ₀, hφ₀, hq_weak₀⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hq₀_bdd
  let q₁ : ℕ → SturmLiouville.IntervalL2 0 Real.pi := fun j ↦ q₀seq (φ₀ j)
  have hq₁_lam : ∀ j, slEigval α (q₁ j) k = lam := fun j ↦
    (mem_spectralLevelSet_iff α k lam (q₁ j)).mp (hq₀_mem (φ₀ j))
  have hq₁_bdd : ∀ j, ‖q₁ j‖ ≤ R := fun j ↦ hq₀_bdd (φ₀ j)
  have hq₁_Q_lim : Tendsto (fun j ↦ ‖q₀ - q₁ j‖ ^ 2) atTop (𝓝 m₀) :=
    hQ_lim.comp hφ₀.tendsto_atTop
  have hB_bdd :
      Bornology.IsBounded (Metric.closedBall (0 : SturmLiouville.IntervalL2 0 Real.pi) R) :=
    Metric.isBounded_closedBall
  obtain ⟨μ, hμ⟩ := cor2_eigval_one_bounded_below α hB_bdd
  have hlam_bdd : ∀ m < k, ∀ j, μ ≤ slEigval α (q₁ j) (m + 1) ∧ slEigval α (q₁ j) (m + 1) ≤ lam :=
    fun m hm j ↦ by
      have h1 : μ ≤ slEigval α (q₁ j) 1 :=
        hμ (q₁ j) (mem_closedBall_zero_iff.mpr (hq₁_bdd j))
      have h2 : slEigval α (q₁ j) 1 ≤ slEigval α (q₁ j) (m + 1) :=
        slEigval_monotone α (q₁ j) le_rfl (Nat.succ_pos m)
      have h3 : slEigval α (q₁ j) (m + 1) ≤ slEigval α (q₁ j) k :=
        slEigval_monotone α (q₁ j) (Nat.succ_pos m) (Nat.succ_le_of_lt hm)
      exact ⟨h1.trans h2, h3.trans_eq (hq₁_lam j)⟩
  obtain ⟨φ, lamLim, uLim, hφ, hlim⟩ :=
    exists_subseq_spectral_limit α q₁ k hq₁_bdd hlam_bdd k le_rfl
  let q₂ : ℕ → SturmLiouville.IntervalL2 0 Real.pi := fun j ↦ q₁ (φ j)
  have hq₂_bdd : ∀ j, ‖q₂ j‖ ≤ R := fun j ↦ hq₁_bdd (φ j)
  have hq₂_weak : Tendsto (fun j ↦ toWeakSpace ℝ (SturmLiouville.IntervalL2 0 Real.pi) (q₂ j))
      atTop (𝓝 (toWeakSpace ℝ (SturmLiouville.IntervalL2 0 Real.pi) qHat)) :=
    hq_weak₀.comp hφ.tendsto_atTop
  have hq₂_Q_lim : Tendsto (fun j ↦ ‖q₀ - q₂ j‖ ^ 2) atTop (𝓝 m₀) :=
    hq₁_Q_lim.comp hφ.tendsto_atTop
  let valL := SturmLiouville.energyValL Real.pi_pos α α
  have hu_norm : ∀ m < k, ‖valL (uLim m)‖ = 1 := fun m hm ↦ by
    have hval_lim : Tendsto (fun j ↦ ‖valL (slEigvec α (q₂ j) (m + 1))‖) atTop
        (𝓝 ‖valL (uLim m)‖) :=
      (valL.continuous.tendsto (uLim m)).norm.comp (hlim m hm).2
    have hconst : (fun j ↦ ‖valL (slEigvec α (q₂ j) (m + 1))‖) = fun _ ↦ (1 : ℝ) :=
      funext fun j ↦ norm_energyValL_slEigvec α (q₂ j) (m + 1)
    rw [hconst] at hval_lim
    exact tendsto_nhds_unique hval_lim tendsto_const_nhds
  have hu_ortho : ∀ m₁ < k, ∀ m₂ < k, m₁ ≠ m₂ → ⟪valL (uLim m₁), valL (uLim m₂)⟫_ℝ = 0 :=
    fun m₁ hm₁ m₂ hm₂ hm12 ↦ by
      have hinner_lim : Tendsto
          (fun j ↦ ⟪valL (slEigvec α (q₂ j) (m₁ + 1)), valL (slEigvec α (q₂ j) (m₂ + 1))⟫_ℝ)
          atTop (𝓝 ⟪valL (uLim m₁), valL (uLim m₂)⟫_ℝ) :=
        ((valL.continuous.tendsto (uLim m₁)).comp (hlim m₁ hm₁).2).inner
          ((valL.continuous.tendsto (uLim m₂)).comp (hlim m₂ hm₂).2)
      have hconst : (fun j ↦ ⟪valL (slEigvec α (q₂ j) (m₁ + 1)),
          valL (slEigvec α (q₂ j) (m₂ + 1))⟫_ℝ) = fun _ ↦ (0 : ℝ) := funext fun j ↦ by
        simp only [valL, slEigvec_apply, Nat.add_sub_cancel, ← SturmLiouville.eigenBasis_apply]
        exact (SturmLiouville.eigenBasis Real.pi_pos α α (q₂ j)).orthonormal.2 hm12
      rw [hconst] at hinner_lim
      exact tendsto_nhds_unique hinner_lim tendsto_const_nhds
  have hbilin_lim : ∀ m < k, ∀ v : SturmLiouville.EnergySpace Real.pi_pos α α,
      SturmLiouville.slBilinForm Real.pi_pos α α qHat (uLim m) v =
        lamLim m * ⟪valL (uLim m), valL v⟫_ℝ := fun m hm v ↦ by
    have hL := slBilinForm_tendsto_of_weak_of_energy_tendsto hq₂_bdd hq₂_weak (hlim m hm).2 v
    have hR : Tendsto (fun j ↦ slEigval α (q₂ j) (m + 1) *
          ⟪valL (slEigvec α (q₂ j) (m + 1)), valL v⟫_ℝ)
        atTop (𝓝 (lamLim m * ⟪valL (uLim m), valL v⟫_ℝ)) :=
      (hlim m hm).1.mul (((valL.continuous.tendsto (uLim m)).comp
        (hlim m hm).2).inner tendsto_const_nhds)
    have heq : (fun j ↦ SturmLiouville.slBilinForm Real.pi_pos α α (q₂ j)
        (slEigvec α (q₂ j) (m + 1)) v) =
        fun j ↦ slEigval α (q₂ j) (m + 1) *
          ⟪valL (slEigvec α (q₂ j) (m + 1)), valL v⟫_ℝ := funext fun j ↦ by
      simpa only [slEigvec_apply, slEigval_apply, Nat.add_sub_cancel] using
        SturmLiouville.slBilinForm_eigvec Real.pi_pos α α (q₂ j) m v
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR
  have hex_idx : ∀ m : ℕ, ∃ (i : ℕ) (c : ℝ), m < k →
      c ≠ 0 ∧ lamLim m = SturmLiouville.eigval Real.pi_pos α α qHat i ∧
      uLim m = c • SturmLiouville.eigvec Real.pi_pos α α qHat i ∧
      SturmLiouville.HasExactRoots (energyFun (uLim m)) 0 Real.pi i := fun m ↦ by
    by_cases hm : m < k
    · obtain ⟨i, c, hc_ne, hlam, hc, hroots⟩ := exists_eigval_index_of_slBilinForm_eq qHat
        (lamLim m) (uLim m) (hu_norm m hm) (hbilin_lim m hm)
      exact ⟨i, c, fun _ ↦ ⟨hc_ne, hlam, hc, hroots⟩⟩
    · exact ⟨0, 1, fun h ↦ (hm h).elim⟩
  choose idx c hc_spec using hex_idx
  have hidx_le : ∀ m < k, idx m ≤ m := fun m hm ↦ by
    obtain ⟨-, -, -, hroots⟩ := hc_spec m hm
    have hu_ne : uLim m ≠ 0 := by
      intro h0
      have hn := hu_norm m hm
      rw [h0, map_zero, norm_zero] at hn
      exact zero_ne_one hn
    have hf_simple := exists_hasDerivAt_ne_zero_of_eigenpair qHat (lamLim m) (uLim m) hu_ne
      (hbilin_lim m hm)
    have hg_lim : ∀ x : ℝ, Tendsto (fun j ↦ energyFun (slEigvec α (q₂ j) (m + 1)) x)
        atTop (𝓝 (energyFun (uLim m) x)) := fun x ↦ by
      have heval : Continuous (fun u : SturmLiouville.EnergySpace Real.pi_pos α α ↦
          energyFun u x) := by
        simpa only [energyFun_apply, Function.comp_def, ContinuousMap.evalCLM_apply] using
          (ContinuousMap.evalCLM ℝ (projIcc 0 Real.pi Real.pi_pos.le x)).continuous.comp
            (SturmLiouville.energyRepL Real.pi_pos α α).continuous
      exact (heval.tendsto (uLim m)).comp (hlim m hm).2
    exact root_count_le_of_tendsto_simple_roots hroots hf_simple
      (fun j ↦ continuous_energyFun _) hg_lim
      (fun j ↦ by
        simpa only [Nat.add_sub_cancel] using hasExactRoots_slEigvec α (q₂ j) (m + 1))
  have hidx_inj : ∀ m₁ < k, ∀ m₂ < k, m₁ ≠ m₂ → idx m₁ ≠ idx m₂ :=
    fun m₁ hm₁ m₂ hm₂ hm12 heq ↦ by
      obtain ⟨hc1_ne, -, hc1, -⟩ := hc_spec m₁ hm₁
      obtain ⟨hc2_ne, -, hc2, -⟩ := hc_spec m₂ hm₂
      have h0 := hu_ortho m₁ hm₁ m₂ hm₂ hm12
      rw [hc1, hc2, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, heq,
        ← SturmLiouville.eigenBasis_apply, real_inner_self_eq_norm_sq,
        (SturmLiouville.eigenBasis Real.pi_pos α α qHat).orthonormal.1 (idx m₂),
        one_pow, mul_one] at h0
      exact (mul_ne_zero hc1_ne hc2_ne) h0
  have hidx_eq : ∀ m < k, idx m = m := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hge : m ≤ idx m := by
        by_contra! hlt
        exact hidx_inj (idx m) (hlt.trans hm) m hm hlt.ne (ih (idx m) hlt (hlt.trans hm))
      exact le_antisymm (hidx_le m hm) hge
  have hk_sub_lt : k - 1 < k := Nat.sub_lt hk one_pos
  have hk_sub_add : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hlamLim_k : lamLim (k - 1) = lam := by
    have hlim_k := (hlim (k - 1) hk_sub_lt).1
    have hconst : (fun j ↦ slEigval α (q₂ j) (k - 1 + 1)) = fun _ ↦ lam := funext fun j ↦ by
      rw [hk_sub_add]
      exact (mem_spectralLevelSet_iff α k lam (q₂ j)).mp (hq₀_mem (φ₀ (φ j)))
    rw [hconst] at hlim_k
    exact tendsto_nhds_unique hlim_k tendsto_const_nhds
  have hqHat_mem : qHat ∈ S := by
    obtain ⟨-, hlam_eq, -, -⟩ := hc_spec (k - 1) hk_sub_lt
    rw [mem_spectralLevelSet_iff, slEigval_apply, ← hidx_eq (k - 1) hk_sub_lt, ← hlam_eq,
      hlamLim_k]
  have hq_sub_weak : Tendsto
      (fun j ↦ toWeakSpace ℝ (SturmLiouville.IntervalL2 0 Real.pi) (q₀ - q₂ j))
      atTop (𝓝 (toWeakSpace ℝ (SturmLiouville.IntervalL2 0 Real.pi) (q₀ - qHat))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have hf_lim := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hq₂_weak f
    simpa only [map_sub] using (tendsto_const_nhds (x := f q₀)).sub hf_lim
  have hrpow := TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace (by norm_num : (1 : ℝ) ≤ 2)
    hq_sub_weak
  have hsq_le_m₀ : ‖q₀ - qHat‖ ^ 2 ≤ m₀ := by
    have hlim_rpow : Tendsto (fun j ↦ ‖q₀ - q₂ j‖ ^ (2 : ℝ)) atTop (𝓝 m₀) := by
      simpa only [Real.rpow_two] using hq₂_Q_lim
    rw [Real.rpow_two, hlim_rpow.liminf_eq] at hrpow
    exact hrpow
  refine ⟨qHat, (isInverseSpectralMin_iff_sq α q₀ k lam qHat).mpr ⟨hqHat_mem, ?_⟩⟩
  rw [isMinOn_iff]
  intro p hp
  exact hsq_le_m₀.trans (csInf_le hm₀_bdd ⟨p, hp, rfl⟩)

end MainTheorem

end Papers.arxiv_1809_00229

end
