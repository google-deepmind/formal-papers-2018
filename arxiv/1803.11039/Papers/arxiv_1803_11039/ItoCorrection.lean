module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongmin Qian, Xingcheng Xu, "Lévy Area
   Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory",
   arXiv:1803.11039, https://arxiv.org/abs/1803.11039, DOI:
   https://doi.org/10.1007/s10473-024-0501-8. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RoughPath.RoughDistance
public import Papers.arxiv_1803_11039.FOUProcess

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# fOU Drift-Area Correction, Non-Geometric Itô Rough Path Lift, and Ergodic Limits

Formalizes the fOU drift-area correction `U^γ(t)` and `φ^γ(t)`, their Remark 2.1 special cases
(`H = 1 / 2` and `Γ = 0`), single-integral representations, finite `1 / (2H)`-variation, the
non-geometric fBM Itô rough path lift `fbmItoStepTwo`, and the ergodic limiting matrices
`C_1(H) = fouLimitingGram` and `C_2(H) = fouLimitingIto` from Sections 2.2 and 4.2.2 of Zhongmin
Qian and Xingcheng Xu (`arXiv:1803.11039v3`), proved under standard Lean axioms.

## Source correspondence

* `arXiv:1803.11039v3`, Section 2.2 (Eqs. (2.5)–(2.6), Remark 2.1, `fOU_ActaMS.tex:268–279`):
  `fouDriftU`, `fouItoCorrection`, `oneFormItoCorrection`, `fouDriftU_half`,
  `fouItoCorrection_half`, `fouDriftU_zero_drift`, `fouItoCorrection_zero_drift`,
  `hasFinitePVariationOn_fouItoCorrection`, `fbmItoStepTwo`, `isPRoughPathOn_fbmItoStepTwo`.
* `arXiv:1803.11039v3`, Section 4.2.2 (Eq. (4.31), `C_1(H)`, `C_2(H)`, `fOU_ActaMS.tex:1471–1487`):
  `fouDriftU_eq_single_integrals`, `fouItoCorrection_eq_single_integrals`, `fouLimitingGram`,
  `fouLimitingIto`, `tendsto_div_fouItoCorrection`, `tendsto_div_neg_sq_smul_fouItoCorrection`,
  `isSymm_fouLimitingGram`, `commute_fouLimitingGram`, `posDef_fouLimitingGram`.

-/

@[expose] public section

namespace Papers.arxiv_1803_11039

open Filter Matrix MeasureTheory RoughPath Set
open scoped ENNReal NNReal Topology

/-! ### 1. Drift-Area Correction `U^γ(t)`, `φ^γ(t)`, Single-Integral Form, and Ergodic Limits -/

section OperatorIntegrals

open scoped Matrix.Norms.Operator

private noncomputable local instance instLinftyOpENormedAddCommMonoid {d : ℕ} :
    ENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ) :=
  @NormedAddCommGroup.toENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ)
    Matrix.linftyOpNormedAddCommGroup

private noncomputable local instance (priority := low) instMatrixOperatorContinuousENorm {d : ℕ} :
    ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  (instLinftyOpENormedAddCommMonoid (d := d)).toContinuousENorm

private noncomputable local instance instMatrixPseudoMetrizableSpace {d : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

private noncomputable def matEntryCLM {d : ℕ} (i j : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Drift-adapted area correction `U^γ(t)` for fOU rough integration (Eq. (2.5),
`fOU_ActaMS.tex:269–271`). -/
noncomputable def fouDriftU {d : ℕ} (H : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  H • (Γ * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s,
    (s ^ (2 * H - 1) - (s - u) ^ (2 * H - 1)) • NormedSpace.exp (-(s - u) • Γ))

@[grind =] theorem fouDriftU_apply {d : ℕ} (H : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    fouDriftU H Γ t = H • (Γ * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s,
      (s ^ (2 * H - 1) - (s - u) ^ (2 * H - 1)) • NormedSpace.exp (-(s - u) • Γ)) := rfl

@[simp] theorem fouDriftU_zero {d : ℕ} (H : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ) :
    fouDriftU H Γ 0 = 0 := by simp [fouDriftU_apply]

/-- fOU-adapted Itô area correction `φ^γ(t) = (1 / 2) I (max t 0)^{2H} - U^γ(t)`. -/
noncomputable def fouItoCorrection {d : ℕ} (H : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((1 / 2 : ℝ) * max t 0 ^ (2 * H)) • (1 : Matrix (Fin d) (Fin d) ℝ) - fouDriftU H Γ t

@[grind =] theorem fouItoCorrection_apply {d : ℕ} (H : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    fouItoCorrection H Γ t =
      ((1 / 2 : ℝ) * max t 0 ^ (2 * H)) • (1 : Matrix (Fin d) (Fin d) ℝ) - fouDriftU H Γ t := rfl

theorem fouItoCorrection_of_nonneg {d : ℕ} (H : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ) {t : ℝ}
    (ht : 0 ≤ t) : fouItoCorrection H Γ t =
      ((1 / 2 : ℝ) * t ^ (2 * H)) • (1 : Matrix (Fin d) (Fin d) ℝ) - fouDriftU H Γ t := by
  rw [fouItoCorrection_apply, max_eq_left ht]

@[simp] theorem fouItoCorrection_zero {d : ℕ} {H : ℝ} (hH : H ≠ 0) (Γ : Matrix (Fin d) (Fin d) ℝ) :
    fouItoCorrection H Γ 0 = 0 := by
  simp [fouItoCorrection_apply, Real.zero_rpow (mul_ne_zero two_ne_zero hH)]

/-- One-form Itô area correction `(1 / 2) I (max t 0)^{2H}` corresponding to `Γ = 0`. -/
noncomputable def oneFormItoCorrection (d : ℕ) (H t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((1 / 2 : ℝ) * max t 0 ^ (2 * H)) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem oneFormItoCorrection_of_nonneg (d : ℕ) (H : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    oneFormItoCorrection d H t = ((1 / 2 : ℝ) * t ^ (2 * H)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [oneFormItoCorrection, max_eq_left ht]

/-- At `H = 1 / 2`, `U^γ(t)` vanishes identically (`arXiv:1803.11039v3`, Remark 2.1). -/
theorem fouDriftU_half {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    fouDriftU (1 / 2) Γ t = 0 := by
  rw [fouDriftU_apply, show 2 * (1 / 2 : ℝ) - 1 = 0 by ring]; simp [Real.rpow_zero]

/-- At `H = 1 / 2` and `0 ≤ t`, `φ^γ(t) = ((1 / 2) * t) • 1` (Remark 2.1). -/
theorem fouItoCorrection_half {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fouItoCorrection (1 / 2) Γ t = ((1 / 2 : ℝ) * t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [fouItoCorrection_of_nonneg (1 / 2) Γ ht, fouDriftU_half, sub_zero,
    show 2 * (1 / 2 : ℝ) = 1 by ring, Real.rpow_one]

/-- For zero drift `Γ = 0`, `U^γ(t)` vanishes (`arXiv:1803.11039v3`, Remark 2.1). -/
theorem fouDriftU_zero_drift {d : ℕ} (H t : ℝ) :
    fouDriftU H (0 : Matrix (Fin d) (Fin d) ℝ) t = 0 := by simp [fouDriftU_apply]

/-- For zero drift `Γ = 0` and `0 ≤ t`, `φ^γ(t) = ((1 / 2) * t^{2H}) • 1` (Remark 2.1). -/
theorem fouItoCorrection_zero_drift {d : ℕ} (H : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fouItoCorrection H (0 : Matrix (Fin d) (Fin d) ℝ) t =
      ((1 / 2 : ℝ) * t ^ (2 * H)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [fouItoCorrection_of_nonneg H 0 ht, fouDriftU_zero_drift, sub_zero]

theorem fouItoCorrection_zero_drift_eq_oneForm {d : ℕ} (H t : ℝ) :
    fouItoCorrection H (0 : Matrix (Fin d) (Fin d) ℝ) t = oneFormItoCorrection d H t := by
  rw [fouItoCorrection_apply, fouDriftU_zero_drift, sub_zero, oneFormItoCorrection]

private lemma exp_smul_comm {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    NormedSpace.exp (r • Γ) * Γ = Γ * NormedSpace.exp (r • Γ) :=
  (hasDerivAt_exp_smul_const Γ r).unique (hasDerivAt_exp_smul_const' Γ r)

private lemma continuous_exp_neg_smul {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun v : ℝ ↦ NormedSpace.exp (-v • Γ)) :=
  NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)

private lemma intervalIntegrable_rpow_smul_cont {d : ℕ} {r : ℝ} (hr : -1 < r)
    {G : ℝ → Matrix (Fin d) (Fin d) ℝ} (hG : Continuous G) (a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ v ^ r • G v) volume a b := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hG.continuousOn
  have hrpow := intervalIntegral.intervalIntegrable_rpow' hr (a := a) (b := b)
  have hm := ((measurable_id.pow_const r).aestronglyMeasurable (μ := volume)).smul
    (hG.aestronglyMeasurable (μ := volume))
  exact ⟨(hrpow.1.norm.mul_const C).mono' hm.restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left
            (hC v (Ioc_subset_Icc_self.trans Icc_subset_uIcc hv)) (norm_nonneg _)),
    (hrpow.2.norm.mul_const C).mono' hm.restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left
            (hC v (Ioc_subset_Icc_self.trans Icc_subset_uIcc' hv)) (norm_nonneg _))⟩

private lemma fouInner_split {d : ℕ} {H : ℝ} (hH : 0 < H) (Γ : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    (∫ u in (0 : ℝ)..s,
        (s ^ (2 * H - 1) - (s - u) ^ (2 * H - 1)) • NormedSpace.exp (-(s - u) • Γ)) =
      s ^ (2 * H - 1) • (∫ v in (0 : ℝ)..s, NormedSpace.exp (-v • Γ)) -
        ∫ v in (0 : ℝ)..s, v ^ (2 * H - 1) • NormedSpace.exp (-v • Γ) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun v : ℝ ↦ (s ^ (2 * H - 1) - v ^ (2 * H - 1)) • NormedSpace.exp (-v • Γ)) s
    (a := 0) (b := s)
  rw [sub_zero, sub_self] at hsub
  rw [show (∫ u in (0 : ℝ)..s, (s ^ (2 * H - 1) - (s - u) ^ (2 * H - 1)) •
      NormedSpace.exp (-(s - u) • Γ)) = ∫ x in (0 : ℝ)..s, (s ^ (2 * H - 1) - x ^ (2 * H - 1)) •
      NormedSpace.exp (-x • Γ) from hsub,
    intervalIntegral.integral_congr fun _ _ ↦ sub_smul _ _ _,
    ← intervalIntegral.integral_smul (s ^ (2 * H - 1)) (fun v ↦ NormedSpace.exp (-v • Γ))]
  exact intervalIntegral.integral_sub
    (((continuous_const (y := s ^ (2 * H - 1))).smul (continuous_exp_neg_smul Γ)).intervalIntegrable
      0 s)
    (intervalIntegrable_rpow_smul_cont (by linarith) (continuous_exp_neg_smul Γ) 0 s)

private lemma mul_fouInner_eq {d : ℕ} {H : ℝ} (hH : 0 < H) (Γ : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    Γ * (∫ u in (0 : ℝ)..s,
        (s ^ (2 * H - 1) - (s - u) ^ (2 * H - 1)) • NormedSpace.exp (-(s - u) • Γ)) =
      s ^ (2 * H - 1) • (1 - NormedSpace.exp (-s • Γ)) -
        Γ * ∫ v in (0 : ℝ)..s, v ^ (2 * H - 1) • NormedSpace.exp (-v • Γ) := by
  have hd (v : ℝ) : HasDerivAt (fun r : ℝ ↦ -NormedSpace.exp (-r • Γ))
      (Γ * NormedSpace.exp (-v • Γ)) v := by
    have h1 : HasDerivAt (fun u ↦ -NormedSpace.exp (u • -Γ))
        (-(NormedSpace.exp (v • -Γ) * -Γ)) v := (hasDerivAt_exp_smul_const (-Γ) v).neg
    rw [exp_smul_comm (-Γ) v] at h1
    simpa only [smul_neg, neg_smul, neg_mul, neg_neg] using h1
  have hL : (∫ v in (0 : ℝ)..s, Γ * NormedSpace.exp (-v • Γ)) =
      Γ * ∫ v in (0 : ℝ)..s, NormedSpace.exp (-v • Γ) :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) Γ).intervalIntegral_comp_comm
      ((continuous_exp_neg_smul Γ).intervalIntegrable 0 s)
  have hftc : (∫ v in (0 : ℝ)..s, Γ * NormedSpace.exp (-v • Γ)) = 1 - NormedSpace.exp (-s • Γ) := by
    simpa [sub_eq_add_neg, add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ ↦ hd v) ((continuous_const.mul (continuous_exp_neg_smul Γ)).intervalIntegrable 0 s)
  rw [fouInner_split hH Γ s, mul_sub, Matrix.mul_smul, ← hL, hftc]

private lemma double_intervalIntegral_triangle {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → Matrix (Fin d) (Fin d) ℝ} (hf : IntervalIntegrable f volume 0 t) :
    (∫ s in (0 : ℝ)..t, ∫ v in (0 : ℝ)..s, f v) = ∫ v in (0 : ℝ)..t, (t - v) • f v := by
  let S : Set ℝ := Ioc 0 t
  let K : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ f p.2)
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict S) :=
    integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne) (hC := by simp)
  have hprod := h1.smul_prod hf.1
  rw [show (fun p : ℝ × ℝ ↦ (1 : ℝ) • f p.2) = fun p ↦ f p.2 by ext p; simp] at hprod
  have hK := hprod.indicator (measurableSet_le measurable_snd measurable_fst)
  have hlhs : (∫ s in S, ∫ v in S, K (s, v)) = ∫ s in (0 : ℝ)..t, ∫ v in (0 : ℝ)..s, f v := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hinter : Iic s ∩ S = Ioc 0 s := by
      ext v; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hs.2⟩⟩
    rw [show (fun v ↦ K (s, v)) = (Iic s).indicator f from funext fun v ↦ by simp [K, indicator],
      MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hinter,
      ← intervalIntegral.integral_of_le hs.1.le]
  have hrhs : (∫ v in S, ∫ s in S, K (s, v)) = ∫ v in (0 : ℝ)..t, (t - v) • f v := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have hinter : Ici v ∩ S = Icc v t := by
      ext s; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hv.1.trans_le h.1, h.2⟩⟩
    rw [show (fun s ↦ K (s, v)) = (Ici v).indicator (fun _ ↦ f v) from
        funext fun s ↦ by simp [K, indicator],
      MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, hinter, setIntegral_const,
      Real.volume_real_Icc_of_le hv.2]
  exact hlhs.symm.trans ((MeasureTheory.integral_prod K hK).symm.trans
    ((MeasureTheory.integral_prod_symm K hK).trans hrhs))

/-- **Single-integral representation of `U^γ(t)`** (`arXiv:1803.11039v3`,
`fOU_ActaMS.tex:1473–1474`). -/
theorem fouDriftU_eq_single_integrals {d : ℕ} {H t : ℝ} (hH : 0 < H) (ht : 0 ≤ t)
    (Γ : Matrix (Fin d) (Fin d) ℝ) : fouDriftU H Γ t =
      ((1 / 2 : ℝ) * t ^ (2 * H)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        H • (∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) • NormedSpace.exp (-s • Γ)) -
        (H * t) • (Γ * ∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) • NormedSpace.exp (-s • Γ)) +
        H • (Γ * ∫ s in (0 : ℝ)..t, s ^ (2 * H) • NormedSpace.exp (-s • Γ)) := by
  let LΓ := ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) Γ
  let f₁ (s : ℝ) : Matrix (Fin d) (Fin d) ℝ := s ^ (2 * H - 1) • NormedSpace.exp (-s • Γ)
  let f₂ (s : ℝ) : Matrix (Fin d) (Fin d) ℝ := s ^ (2 * H) • NormedSpace.exp (-s • Γ)
  have hf₁ := intervalIntegrable_rpow_smul_cont (r := 2 * H - 1) (by linarith)
    (continuous_exp_neg_smul Γ) 0 t
  have hf₂ := intervalIntegrable_rpow_smul_cont (r := 2 * H) (by linarith)
    (continuous_exp_neg_smul Γ) 0 t
  have hF_cont : Continuous (fun s : ℝ ↦ ∫ v in (0 : ℝ)..s, f₁ v) :=
    intervalIntegral.continuous_primitive (fun a b ↦
      intervalIntegrable_rpow_smul_cont (by linarith) (continuous_exp_neg_smul Γ) a b) 0
  have hin_int : IntervalIntegrable (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s,
      (s ^ (2 * H - 1) - (s - u) ^ (2 * H - 1)) • NormedSpace.exp (-(s - u) • Γ)) volume 0 t :=
    IntervalIntegrable.congr_ae
      ((intervalIntegrable_rpow_smul_cont (r := 2 * H - 1) (by linarith)
        (intervalIntegral.continuous_primitive
          (fun u v ↦ (continuous_exp_neg_smul Γ).intervalIntegrable u v) 0) 0 t).sub
        (hF_cont.intervalIntegrable 0 t)) (.of_forall fun s ↦ (fouInner_split hH Γ s).symm)
  have hrpow := intervalIntegral.intervalIntegrable_rpow' (r := 2 * H - 1) (by linarith)
    (a := 0) (b := t)
  have h1_int : IntervalIntegrable
      (fun s : ℝ ↦ s ^ (2 * H - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) volume 0 t :=
    ⟨hrpow.1.smul_const _, hrpow.2.smul_const _⟩
  have hL2 : (∫ s in (0 : ℝ)..t, Γ * ∫ v in (0 : ℝ)..s, f₁ v) =
      Γ * ∫ s in (0 : ℝ)..t, ∫ v in (0 : ℝ)..s, f₁ v :=
    LΓ.intervalIntegral_comp_comm (hF_cont.intervalIntegrable 0 t)
  have hL1 : (∫ s in (0 : ℝ)..t, Γ * ∫ u in (0 : ℝ)..s,
        (s ^ (2 * H - 1) - (s - u) ^ (2 * H - 1)) • NormedSpace.exp (-(s - u) • Γ)) =
      Γ * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s,
        (s ^ (2 * H - 1) - (s - u) ^ (2 * H - 1)) • NormedSpace.exp (-(s - u) • Γ) :=
    LΓ.intervalIntegral_comp_comm hin_int
  have hsplit : (∫ s in (0 : ℝ)..t, Γ * ∫ u in (0 : ℝ)..s,
        (s ^ (2 * H - 1) - (s - u) ^ (2 * H - 1)) • NormedSpace.exp (-(s - u) • Γ)) =
      (∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) -
        (∫ s in (0 : ℝ)..t, f₁ s) - Γ * ∫ s in (0 : ℝ)..t, ∫ v in (0 : ℝ)..s, f₁ v := by
    have hdiff := IntervalIntegrable.congr_ae (h1_int.sub hf₁)
      (.of_forall fun _ ↦ (smul_sub _ _ _).symm)
    have hmul_int : IntervalIntegrable (fun s : ℝ ↦ Γ * ∫ v in (0 : ℝ)..s, f₁ v) volume 0 t :=
      (continuous_const.mul hF_cont).intervalIntegrable 0 t
    simp_rw [mul_fouInner_eq hH Γ]
    rw [intervalIntegral.integral_sub hdiff hmul_int,
      hL2, show (∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) • (1 - NormedSpace.exp (-s • Γ))) =
        ∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) • (1 : Matrix (Fin d) (Fin d) ℝ) - f₁ s from
        intervalIntegral.integral_congr fun _ _ ↦ smul_sub _ _ _,
      intervalIntegral.integral_sub h1_int hf₁]
  have hpow : H • (∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      ((1 / 2 : ℝ) * t ^ (2 * H)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hL : (∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (∫ s in (0 : ℝ)..t, s ^ (2 * H - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Matrix (Fin d) (Fin d) ℝ))
        |>.intervalIntegral_comp_comm hrpow
    have h2H : (2 * H : ℝ) ≠ 0 := by positivity
    rw [hL, integral_rpow (Or.inl (by linarith)), show 2 * H - 1 + 1 = 2 * H by ring,
      Real.zero_rpow h2H, sub_zero, smul_smul]; congr 1; field_simp [h2H]
  have htri : (∫ s in (0 : ℝ)..t, ∫ v in (0 : ℝ)..s, f₁ v) =
      t • (∫ s in (0 : ℝ)..t, f₁ s) - ∫ s in (0 : ℝ)..t, f₂ s := by
    have htf₁ : IntervalIntegrable (fun v ↦ t • f₁ v) volume 0 t := ⟨hf₁.1.smul t, hf₁.2.smul t⟩
    rw [double_intervalIntegral_triangle ht hf₁,
      intervalIntegral.integral_congr_ae (g := fun v ↦ t • f₁ v - f₂ v) (.of_forall fun v hv ↦ by
        rw [uIoc_of_le ht] at hv; dsimp only [f₁, f₂]
        rw [sub_smul, smul_smul, smul_smul, show v * v ^ (2 * H - 1) = v ^ (2 * H) by
          rw [mul_comm, ← Real.rpow_add_one hv.1.ne' (2 * H - 1)]; congr 1; ring]),
      intervalIntegral.integral_sub htf₁ hf₂, intervalIntegral.integral_smul]
  rw [fouDriftU_apply, ← hL1, hsplit, htri, mul_sub, Matrix.mul_smul, smul_sub, smul_sub, smul_sub,
    hpow, smul_smul H t]; dsimp only [f₁, f₂]; abel

/-- **Single-integral representation of `φ^γ(t)`** (`arXiv:1803.11039v3`,
`fOU_ActaMS.tex:1479–1480`). -/
theorem fouItoCorrection_eq_single_integrals {d : ℕ} {H t : ℝ} (hH : 0 < H) (ht : 0 ≤ t)
    (Γ : Matrix (Fin d) (Fin d) ℝ) : fouItoCorrection H Γ t =
      H • (∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) • NormedSpace.exp (-s • Γ)) +
        (H * t) • (Γ * ∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) • NormedSpace.exp (-s • Γ)) -
        H • (Γ * ∫ s in (0 : ℝ)..t, s ^ (2 * H) • NormedSpace.exp (-s • Γ)) := by
  rw [fouItoCorrection_of_nonneg H Γ ht, fouDriftU_eq_single_integrals hH ht Γ]; abel

/-- Continuity of `fouItoCorrection H Γ` on `[0, T]` (`0 < H`). -/
theorem continuousOn_fouItoCorrection {d : ℕ} {H : ℝ} (hH : 0 < H) (T : ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℝ) : ContinuousOn (fouItoCorrection H Γ) (Icc 0 T) := by
  let LΓ := ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) Γ
  have hF₁ := intervalIntegral.continuous_primitive (fun a b ↦
    intervalIntegrable_rpow_smul_cont (r := 2 * H - 1) (by linarith)
      (continuous_exp_neg_smul Γ) a b) 0
  have hF₂ := intervalIntegral.continuous_primitive (fun a b ↦
    intervalIntegrable_rpow_smul_cont (r := 2 * H) (by linarith) (continuous_exp_neg_smul Γ) a b) 0
  exact ((((continuous_const (y := H)).smul hF₁).add
      (((continuous_const (y := H)).mul continuous_id).smul (LΓ.continuous.comp hF₁))).sub
      ((continuous_const (y := H)).smul (LΓ.continuous.comp hF₂))).continuousOn.congr
    fun t ht ↦ fouItoCorrection_eq_single_integrals hH ht.1 Γ

/-- Continuity of `fouDriftU H Γ` on `[0, T]` (`0 < H`). -/
theorem continuousOn_fouDriftU {d : ℕ} {H : ℝ} (hH : 0 < H) (T : ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℝ) : ContinuousOn (fouDriftU H Γ) (Icc 0 T) := by
  have h1 : Continuous (fun t : ℝ ↦
      ((1 / 2 : ℝ) * max t 0 ^ (2 * H)) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      fun _ ↦ Or.inr (by positivity))).smul continuous_const
  exact (h1.continuousOn.sub (continuousOn_fouItoCorrection hH T Γ)).congr fun t _ ↦ by
    dsimp only [Pi.sub_apply]; rw [fouItoCorrection_apply]; abel

private noncomputable def rpowExpPrimitive {d : ℕ} (r : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∫ u in (0 : ℝ)..t, u ^ r • NormedSpace.exp (-u • Γ)

private lemma fouItoCorrection_eq_rpowExpPrimitive {d : ℕ} {H t : ℝ} (hH : 0 < H) (ht : 0 ≤ t)
    (Γ : Matrix (Fin d) (Fin d) ℝ) :
    fouItoCorrection H Γ t = H • rpowExpPrimitive (2 * H - 1) Γ t +
      (H * t) • (Γ * rpowExpPrimitive (2 * H - 1) Γ t) -
      H • (Γ * rpowExpPrimitive (2 * H) Γ t) :=
  fouItoCorrection_eq_single_integrals hH ht Γ

private lemma abs_entry_rpow_primitive_sub_le {d : ℕ} {r T : ℝ} (hr : -1 < r)
    (Γ : Matrix (Fin d) (Fin d) ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ∀ i j : Fin d,
      |((rpowExpPrimitive r Γ t - rpowExpPrimitive r Γ s) i j)| ≤
        M * (t ^ (r + 1) - s ^ (r + 1)) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_exp_neg_smul Γ).continuousOn
  refine ⟨max M₀ 0 / (r + 1), div_nonneg (le_max_right _ _) (by linarith),
    fun s hs t ht hst i j ↦ ?_⟩
  have hdiff : rpowExpPrimitive r Γ t - rpowExpPrimitive r Γ s =
      ∫ u in s..t, u ^ r • NormedSpace.exp (-u • Γ) := by
    rw [rpowExpPrimitive, rpowExpPrimitive, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rpow_smul_cont hr (continuous_exp_neg_smul Γ) 0 s)
      (intervalIntegrable_rpow_smul_cont hr (continuous_exp_neg_smul Γ) s t)]; abel
  have hpt : ∀ᵐ u ∂volume, u ∈ Ioc s t →
      ‖u ^ r • NormedSpace.exp (-u • Γ)‖ ≤ u ^ r * max M₀ 0 := .of_forall fun u hu ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hs.1.trans hu.1.le) r)]
    exact mul_le_mul_of_nonneg_left
      ((hM₀ u ⟨hs.1.trans hu.1.le, hu.2.trans ht.2⟩).trans (le_max_left M₀ 0))
      (Real.rpow_nonneg (hs.1.trans hu.1.le) r)
  have hle := intervalIntegral.norm_integral_le_of_norm_le hst hpt
    ((intervalIntegral.intervalIntegrable_rpow' hr).mul_const (max M₀ 0))
  rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl hr)] at hle
  have hent : |((∫ u in s..t, u ^ r • NormedSpace.exp (-u • Γ)) i j)| ≤
      ‖∫ u in s..t, u ^ r • NormedSpace.exp (-u • Γ)‖ := by
    simpa only [Real.norm_eq_abs] using
      Matrix.norm_apply_le_linfty_opNorm (∫ u in s..t, u ^ r • NormedSpace.exp (-u • Γ)) i j
  rw [hdiff]
  exact hent.trans (hle.trans_eq (by ring))

/-! ### 2. Limiting Matrices `C_1(H), C_2(H)` and Scaling Limit (Eq. (4.31)) -/

/-- Limiting ergodic Gram matrix `C_1(H) = (σ^2 H) ∫_0^∞ s^{2H-1} e^{-s Γ} ds` (Prop. 4.3). -/
noncomputable def fouLimitingGram {d : ℕ} (H σ : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (σ ^ 2 * H) • ∫ s in Ioi (0 : ℝ), s ^ (2 * H - 1) • NormedSpace.exp (-s • Γ)

/-- Limiting Itô rough integral matrix `C_2(H) = -Γ C_1(H)` (Corollary 4.5). -/
noncomputable def fouLimitingIto {d : ℕ} (H σ : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := -(Γ * fouLimitingGram H σ Γ)

private lemma diagonal_eq_sum_single {d : ℕ} (c : Fin d → ℝ) :
    Matrix.diagonal c = ∑ k : Fin d, c k • Matrix.single k k (1 : ℝ) := by
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hij
  · subst hij; simp
  · exact (Finset.sum_eq_zero fun k _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h.1.symm.trans h.2) hij).symm

private lemma rpow_smul_exp_eq_spectral_sum {d : ℕ} {Γ U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} (hU : U * Uᵀ = 1) (hUt : Uᵀ * U = 1)
    (hdiag : U * Γ * Uᵀ = Matrix.diagonal lam) (q s : ℝ) :
    s ^ q • NormedSpace.exp (-s • Γ) =
      ∑ k : Fin d, (s ^ q * Real.exp (-(lam k * s))) • (Uᵀ * Matrix.single k k 1 * U) := by
  let u : (Matrix (Fin d) (Fin d) ℝ)ˣ := ⟨Uᵀ, U, hUt, hU⟩
  have hΓ_eq : Γ = Uᵀ * Matrix.diagonal lam * U := by
    rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUt, Matrix.one_mul,
      Matrix.mul_assoc, hUt, Matrix.mul_one]
  have hd : -s • Matrix.diagonal lam = Matrix.diagonal (fun k ↦ -(lam k * s)) := by
    ext i j; simp [Matrix.diagonal_apply, mul_ite, mul_comm]
  have hexp : NormedSpace.exp (-s • Γ) =
      Uᵀ * Matrix.diagonal (fun k ↦ Real.exp (-(lam k * s))) * U := by
    have hc := Matrix.exp_units_conj u (-s • Matrix.diagonal lam)
    change NormedSpace.exp (Uᵀ * (-s • Matrix.diagonal lam) * U) =
      Uᵀ * NormedSpace.exp (-s • Matrix.diagonal lam) * U at hc
    rwa [Matrix.mul_smul, Matrix.smul_mul, ← hΓ_eq, hd, Matrix.exp_diagonal,
      show NormedSpace.exp (fun k ↦ -(lam k * s)) = fun k ↦ Real.exp (-(lam k * s)) from
        funext fun k ↦ by simp [Real.exp_eq_exp_ℝ]] at hc
  have hsmul_mat : s ^ q • (Uᵀ * Matrix.diagonal (fun k ↦ Real.exp (-(lam k * s))) * U) =
      Uᵀ * Matrix.diagonal (fun k ↦ s ^ q * Real.exp (-(lam k * s))) * U := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2; ext i j
    simp [Matrix.diagonal_apply, mul_ite]
  rw [hexp, hsmul_mat, diagonal_eq_sum_single, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma integrableOn_scalar_rpow_exp_Ioi {q c : ℝ} (hq : -1 < q) (hc : 0 < c) :
    Integrable (fun s : ℝ ↦ s ^ q * Real.exp (-(c * s))) (volume.restrict (Ioi 0)) := by
  have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := q + 1) (r := c) (by linarith) hc
  rw [add_sub_cancel_right] at hval
  have hpos : 0 < (1 / c) ^ (q + 1) * Real.Gamma (q + 1) :=
    mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hc) _) (Real.Gamma_pos_of_pos (by linarith))
  exact by_contra fun hnot ↦ hpos.ne' (hval.symm.trans (MeasureTheory.integral_undef hnot))

private lemma integrableOn_rpow_smul_exp_Ioi {d : ℕ} {q : ℝ} (hq : -1 < q)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) :
    @IntegrableOn ℝ (Matrix (Fin d) (Fin d) ℝ) Real.measurableSpace
      (Matrix.linftyOpTopologicalSpace (Fin d) (Fin d) ℝ)
      SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm
      (fun s : ℝ ↦ s ^ q • NormedSpace.exp (-s • Γ)) (Ioi 0) volume := by
  obtain ⟨U, lam, hU, hUt, hdiag, hlam⟩ := exists_orthogonal_conj_diagonal_of_posDef hΓ
  have hsp := funext (rpow_smul_exp_eq_spectral_sum hU hUt hdiag q)
  dsimp only [IntegrableOn]
  rw [hsp]
  let _top : TopologicalSpace (Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.linftyOpTopologicalSpace (Fin d) (Fin d) ℝ
  exact integrable_finsetSum Finset.univ fun k _ ↦
    (integrableOn_scalar_rpow_exp_Ioi hq (hlam k)).smul_const (Uᵀ * Matrix.single k k 1 * U)

/-- **Asymptotic scaling limit of `φ^γ(t) / t`** (`arXiv:1803.11039v3`, Eq. (4.31),
`fOU_ActaMS.tex:1485–1487`). -/
theorem tendsto_div_fouItoCorrection {d : ℕ} {H : ℝ} (hH : 0 < H)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • fouItoCorrection H Γ t) atTop
      (𝓝 (H • (Γ * ∫ s in Ioi (0 : ℝ), s ^ (2 * H - 1) • NormedSpace.exp (-s • Γ)))) := by
  let LΓ := ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) Γ
  have ht₁ := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_rpow_smul_exp_Ioi (by linarith : -1 < 2 * H - 1) hΓ) tendsto_id
  have ht₂ := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_rpow_smul_exp_Ioi (by linarith : -1 < 2 * H) hΓ) tendsto_id
  simp only [id_eq] at ht₁ ht₂
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹ * H) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const H
  have h1 := hinv.smul ht₁; simp only [zero_smul] at h1
  have h2 : Tendsto (fun t : ℝ ↦ H • (Γ * ∫ s in (0 : ℝ)..t,
      s ^ (2 * H - 1) • NormedSpace.exp (-s • Γ))) atTop
      (𝓝 (H • (Γ * ∫ s in Ioi (0 : ℝ), s ^ (2 * H - 1) • NormedSpace.exp (-s • Γ)))) :=
    (LΓ.continuous.tendsto _ |>.comp ht₁).const_smul H
  have h3 := hinv.smul (LΓ.continuous.tendsto _ |>.comp ht₂); simp only [zero_smul] at h3
  have hsum := (h1.add h2).sub h3; simp only [zero_add, sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [LΓ, ContinuousLinearMap.mul_apply', Function.comp_apply]
  rw [fouItoCorrection_eq_single_integrals hH ht.le Γ, smul_sub, smul_add, smul_smul, smul_smul,
    smul_smul, show t⁻¹ * (H * t) = H by field_simp [ht.ne']]

/-- Scaling limit `t⁻¹ • (-σ^2 • φ^γ(t)) → fouLimitingIto H σ Γ = C_2(H)` as `t → ∞`. -/
theorem tendsto_div_neg_sq_smul_fouItoCorrection {d : ℕ} {H : ℝ} (hH : 0 < H) (σ : ℝ)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (-(σ ^ 2 • fouItoCorrection H Γ t))) atTop
      (𝓝 (fouLimitingIto H σ Γ)) := by
  refine (((tendsto_div_fouItoCorrection hH hΓ).const_smul (-(σ ^ 2))).congr fun t ↦ ?_).trans_eq ?_
  · rw [smul_neg, neg_smul, smul_comm]
  · rw [fouLimitingIto, fouLimitingGram, Matrix.mul_smul, neg_smul, smul_smul]

/-- Symmetry of `fouLimitingGram H σ Γ` whenever `Γ` is symmetric. -/
theorem isSymm_fouLimitingGram {d : ℕ} (H σ : ℝ) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.IsSymm) :
    (fouLimitingGram H σ Γ).IsSymm := by
  obtain ⟨U, lam, hU, hUt, hdiag⟩ := exists_orthogonal_conj_diagonal_of_isSymm hΓ
  let f (s : ℝ) : Matrix (Fin d) (Fin d) ℝ := s ^ (2 * H - 1) • NormedSpace.exp (-s • Γ)
  have hpt (s : ℝ) : (f s)ᵀ = f s := by
    dsimp only [f]; rw [rpow_smul_exp_eq_spectral_sum hU hUt hdiag (2 * H - 1) s,
      Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_single, Matrix.mul_assoc]
  by_cases hint :
      (let _top := Matrix.linftyOpTopologicalSpace (Fin d) (Fin d) ℝ;
        Integrable f (volume.restrict (Ioi (0 : ℝ))))
  · rw [Matrix.IsSymm, fouLimitingGram, Matrix.transpose_smul]; congr 1
    ext i j
    rw [Matrix.transpose_apply]
    have h1 := ((matEntryCLM j i).integral_comp_comm hint).symm
    have h2 := (matEntryCLM i j).integral_comp_comm hint
    have h3 : (∫ s in Ioi (0 : ℝ), (matEntryCLM j i) (f s)) =
        ∫ s in Ioi (0 : ℝ), (matEntryCLM i j) (f s) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        have h := congrFun (congrFun (hpt s) i) j
        dsimp only [matEntryCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
        exact h
    exact h1.trans (h3.trans h2)
  · rw [Matrix.IsSymm, fouLimitingGram, MeasureTheory.integral_undef hint, smul_zero,
      Matrix.transpose_zero]

/-- `Γ` commutes with `fouLimitingGram H σ Γ` for every matrix `Γ`. -/
theorem commute_fouLimitingGram {d : ℕ} (H σ : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ) :
    Γ * fouLimitingGram H σ Γ = fouLimitingGram H σ Γ * Γ := by
  let f (s : ℝ) : Matrix (Fin d) (Fin d) ℝ := s ^ (2 * H - 1) • NormedSpace.exp (-s • Γ)
  by_cases hint :
      (let _top := Matrix.linftyOpTopologicalSpace (Fin d) (Fin d) ℝ;
        Integrable f (volume.restrict (Ioi (0 : ℝ))))
  · have h1 : (∫ s in Ioi (0 : ℝ), Γ * f s) = Γ * ∫ s in Ioi (0 : ℝ), f s :=
      (ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) Γ).integral_comp_comm hint
    have h2 : (∫ s in Ioi (0 : ℝ), f s * Γ) = (∫ s in Ioi (0 : ℝ), f s) * Γ :=
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ)).flip Γ).integral_comp_comm hint
    rw [fouLimitingGram, Matrix.mul_smul, Matrix.smul_mul]; congr 1; rw [← h1, ← h2]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      dsimp only [f]; rw [Matrix.mul_smul, Matrix.smul_mul, exp_smul_comm]
  · rw [fouLimitingGram, MeasureTheory.integral_undef hint, smul_zero, mul_zero, zero_mul]

/-- Positive definiteness of `fouLimitingGram H σ Γ` (`C_1(H)`) for `σ ≠ 0`, `0 < H`, `Γ.PosDef`. -/
theorem posDef_fouLimitingGram {d : ℕ} {H σ : ℝ} (hH : 0 < H) (hσ : σ ≠ 0)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) : (fouLimitingGram H σ Γ).PosDef := by
  obtain ⟨U, lam, hU, hUt, hdiag, hlam⟩ := exists_orthogonal_conj_diagonal_of_posDef hΓ
  let c (k : Fin d) : ℝ := σ ^ 2 * H * ((1 / lam k) ^ (2 * H) * Real.Gamma (2 * H))
  have hc_pos (k : Fin d) : 0 < c k :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hσ) hH)
      (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr (hlam k)) _)
        (Real.Gamma_pos_of_pos (by positivity)))
  have hspec : fouLimitingGram H σ Γ = Uᵀ * Matrix.diagonal c * U := by
    rw [fouLimitingGram, funext (rpow_smul_exp_eq_spectral_sum hU hUt hdiag (2 * H - 1)),
      integral_finsetSum Finset.univ fun k _ ↦
        (integrableOn_scalar_rpow_exp_Ioi (by linarith) (hlam k)).smul_const _,
      Finset.smul_sum, diagonal_eq_sum_single, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_const, smul_smul, Matrix.mul_smul, Matrix.smul_mul]; congr 1
    exact (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2 * H) (r := lam k)
      (by positivity) (hlam k)).symm ▸ rfl
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_fouLimitingGram H σ (Matrix.isHermitian_iff_isSymm.mp hΓ.isHermitian)))
    fun v hv ↦ ?_
  have hUv_ne : U.mulVec v ≠ 0 := fun h0 ↦ hv <| by
    rw [← Matrix.one_mulVec v, ← hUt, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hUv_ne
  simp only [star_trivial]
  rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose,
    show dotProduct (U.mulVec v) ((Matrix.diagonal c).mulVec (U.mulVec v)) =
      ∑ k : Fin d, c k * (U.mulVec v k) ^ 2 by
      simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun k _ ↦ by ring]
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hc_pos k).le (sq_nonneg _))
    ⟨k₀, Finset.mem_univ k₀, mul_pos (hc_pos k₀) (sq_pos_of_ne_zero hk₀)⟩

end OperatorIntegrals

/-! ### 3. Finite `1 / (2H)`-Variation and Non-Geometric Itô Rough Path Lift (`fbmItoStepTwo`) -/

section FrobeniusPVariation

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_le_of_entry_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ i j : Fin d, |A i j| ≤ C) : ‖A‖ ≤ (d : ℝ) * C := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hsum0 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ (2 : ℝ) := by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum0,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  calc ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ (2 : ℝ)
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, C ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [Real.rpow_two, Real.norm_eq_abs]; exact sq_le_sq₀ (abs_nonneg _) hC |>.mpr (hA i j)
    _ = ((d : ℝ) * C) ^ 2 := by simp [Finset.sum_const]; ring

private lemma hasFinitePVariationOn_one_rpow_primitive {d : ℕ} {r T : ℝ} (hr : -1 < r)
    (Γ : Matrix (Fin d) (Fin d) ℝ) :
    HasFinitePVariationOn 1 (rpowExpPrimitive r Γ) (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · obtain ⟨M, hM, hbd⟩ := abs_entry_rpow_primitive_sub_le hr Γ (d := d)
    have hr1 : 0 < r + 1 := by linarith
    let ω : ℝ × ℝ → ℝ≥0 := fun st ↦
      if st.1 ≤ st.2 then Real.toNNReal (max st.2 0 ^ (r + 1) - max st.1 0 ^ (r + 1)) else 0
    have hmono : ∀ ⦃s t : ℝ⦄, s ≤ t → max s 0 ^ (r + 1) ≤ max t 0 ^ (r + 1) := fun _ _ hst ↦
      Real.rpow_le_rpow (le_max_right _ 0) (max_le_max_right 0 hst) hr1.le
    refine (hasFinitePVariationOn_iff_exists_control zero_lt_one).mpr
      ⟨ω, (d : ℝ) * M, ⟨fun _ _ ↦ by simp [ω], fun s u t _ _ _ hsu hut ↦ by
        rw [← NNReal.coe_le_coe, NNReal.coe_add]
        simp only [ω, hsu, hut, hsu.trans hut, ↓reduceIte,
          Real.coe_toNNReal _ (sub_nonneg.mpr (hmono _))]; linarith⟩,
        by positivity, fun s t hs ht hst ↦ ?_⟩
    have hω_val : (ω (s, t) : ℝ) ^ (1 / (1 : ℝ)) = t ^ (r + 1) - s ^ (r + 1) := by
      simp only [div_one, Real.rpow_one, ω, hst, ↓reduceIte, max_eq_left hs.1, max_eq_left ht.1]
      exact Real.coe_toNNReal _ (sub_nonneg.mpr (Real.rpow_le_rpow hs.1 hst hr1.le))
    rw [hω_val]
    refine (frobenius_norm_le_of_entry_le
      (mul_nonneg hM (sub_nonneg.mpr (Real.rpow_le_rpow hs.1 hst hr1.le)))
      (hbd s hs t ht hst)).trans_eq ?_
    ring
  · rw [Icc_eq_empty hT]; exact hasFinitePVariationOn_empty _ _

/-- Finite `1`-variation of `fouItoCorrection H Γ` on `[0, T]` (`0 < H`). -/
theorem hasFinitePVariationOn_one_fouItoCorrection {d : ℕ} {H : ℝ} (hH : 0 < H) (T : ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℝ) :
    HasFinitePVariationOn 1 (fouItoCorrection H Γ) (Icc 0 T) := by
  let LΓ := ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) Γ
  have hv₁ := hasFinitePVariationOn_one_rpow_primitive (r := 2 * H - 1) (by linarith) Γ (T := T)
  have hvΓ₁ := LΓ.hasFinitePVariationOn_comp zero_le_one hv₁
  have hvΓ₂ := LΓ.hasFinitePVariationOn_comp zero_le_one
    (hasFinitePVariationOn_one_rpow_primitive (r := 2 * H) (by linarith) Γ (T := T))
  have hHt := ((hasFinitePVariationOn_one_iff id (Icc 0 T)).mpr
    (BoundedVariationOn.id_Icc 0 T)).const_smul zero_le_one H
  have hbilin := hasFinitePVariationOn_bilinear le_rfl
    (ContinuousLinearMap.lsmul ℝ ℝ (E := Matrix (Fin d) (Fin d) ℝ))
    (add_nonneg (norm_nonneg _) (pVariationSeminorm_nonneg _ _ _))
    (add_nonneg (norm_nonneg _) (pVariationSeminorm_nonneg _ _ _))
    (fun _ ht ↦ norm_apply_le_of_hasFinitePVariationOn zero_lt_one hHt ht)
    (fun _ ht ↦ norm_apply_le_of_hasFinitePVariationOn zero_lt_one hvΓ₁ ht) hHt hvΓ₁
  exact (((hv₁.const_smul zero_le_one H).add hbilin le_rfl).sub
    (hvΓ₂.const_smul zero_le_one H) le_rfl).congr
    fun t ht ↦ (fouItoCorrection_eq_rpowExpPrimitive hH ht.1 Γ).symm

/-- **Finite `1 / (2H)`-variation of `φ^γ`** (`arXiv:1803.11039v3`, Section 2.2,
`fOU_ActaMS.tex:272`). -/
theorem hasFinitePVariationOn_fouItoCorrection {d : ℕ} {H : ℝ} (hH₀ : 0 < H)
    (hH₁ : H ≤ 1 / 2) (T : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ) :
    HasFinitePVariationOn (1 / (2 * H)) (fouItoCorrection H Γ) (Icc 0 T) :=
  (hasFinitePVariationOn_one_fouItoCorrection hH₀ T Γ).of_le zero_lt_one
    ((one_le_div (by positivity)).mpr (by linarith))

/-- fOU-adapted Itô step-two lift of fBM (`arXiv:1803.11039v3`, Eq. (2.6),
`fOU_ActaMS.tex:273–275`). -/
noncomputable def fbmItoStepTwo {d : ℕ} (H : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (st : ℝ × ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  𝔹 st - (fouItoCorrection H Γ st.2 - fouItoCorrection H Γ st.1)

@[simp, grind =] theorem fbmItoStepTwo_apply {d : ℕ} (H : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (st : ℝ × ℝ) :
    fbmItoStepTwo H Γ 𝔹 st = 𝔹 st - (fouItoCorrection H Γ st.2 - fouItoCorrection H Γ st.1) := rfl

/-- Exact Chen-multiplicativity invariance of `fbmItoStepTwo` on any subset `S ⊆ ℝ`. -/
theorem isChenMultiplicativeOn_fbmItoStepTwo_iff {d : ℕ} (H : ℝ) (Γ : Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (S : Set ℝ) :
    IsChenMultiplicativeOn (matrixOuterProdCLM d).toLinearMap₁₂
        (fun st ↦ (chordalIncrement B st, fbmItoStepTwo H Γ 𝔹 st)) S ↔
      IsChenMultiplicativeOn (matrixOuterProdCLM d).toLinearMap₁₂
        (fun st ↦ (chordalIncrement B st, 𝔹 st)) S := by
  simp only [isChenMultiplicativeOn_iff]
  refine ⟨fun h s u t hs hu ht ↦ ?_, fun h s u t hs hu ht ↦ ?_⟩ <;>
    { have h' := congrArg Prod.snd (h hs hu ht); ext i j
      · simp [chordalIncrement_apply]
      · have hij := congrFun (congrFun h' i) j
        simp only [fbmItoStepTwo_apply, snd_chenMul, Matrix.sub_apply, Matrix.add_apply] at hij ⊢
        linarith }

/-- **Step-two `p`-rough path preservation for `fbmItoStepTwo`** (Eq. (2.7)). -/
theorem isPRoughPathOn_fbmItoStepTwo {d : ℕ} {H p T : ℝ} (hH : 0 < H)
    (Γ : Matrix (Fin d) (Fin d) ℝ) {B : ℝ → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsPRoughPathOn (matrixOuterProdCLM d) p B 𝔹 0 T) :
    IsPRoughPathOn (matrixOuterProdCLM d) p B (fbmItoStepTwo H Γ 𝔹) 0 T := by
  rcases hB with ⟨hp2, hp3, hchen, hcB, hc𝔹, hvB, hv𝔹⟩
  have hp_half : 1 ≤ p / 2 := by linarith
  have hcφ := continuousOn_fouItoCorrection hH T Γ
  have hcφ_inc : ContinuousOn (chordalIncrement (fouItoCorrection H Γ)) (Icc 0 T ×ˢ Icc 0 T) :=
    (hcφ.comp (continuousOn_snd (s := Icc 0 T ×ˢ Icc 0 T)) fun _ h ↦ h.2).sub
      (hcφ.comp (continuousOn_fst (s := Icc 0 T ×ˢ Icc 0 T)) fun _ h ↦ h.1)
  have hvφ : HasFiniteTwoParamPVar (p / 2) (chordalIncrement (fouItoCorrection H Γ)) 0 T :=
    (hasFiniteTwoParamPVar_chordalIncrement_iff (p / 2) (fouItoCorrection H Γ) 0 T).mpr
      ((hasFinitePVariationOn_one_fouItoCorrection hH T Γ).of_le zero_lt_one hp_half)
  exact ⟨hp2, hp3, (isChenMultiplicativeOn_fbmItoStepTwo_iff H Γ B 𝔹 (Icc 0 T)).mpr hchen,
    hcB, hc𝔹.sub hcφ_inc, hvB, hv𝔹.sub hvφ hp_half⟩

end FrobeniusPVariation

end Papers.arxiv_1803_11039
