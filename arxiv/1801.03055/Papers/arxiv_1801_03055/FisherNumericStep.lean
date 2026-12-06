module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Christine E. Heitsch,
   "Deconvolving RNA Base Pairing Signals", arXiv:1801.03055 (v2),
   https://arxiv.org/abs/1801.03055, DOI: https://doi.org/10.1007/s11538-020-00804-0. Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1801_03055.FisherNumericODE

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1801_03055.FisherNumericEvalA
import Papers.arxiv_1801_03055.FisherNumericEvalB

/-!
# Soundness of Second-Order Mesh Integration over `[-19/1000, 200]`

Defines the mesh state invariant `StateValid`, proves soundness of `step2`, `iterBlock`, `runSeg`,
and `initAtM19`, and chains the kernel-verified chunk evaluations `runChunk1_eq`..`runChunk6_eq`
to establish the certified bound
$\int_{-19/1000}^{200} I_{1\mathrm{D}}(t)\,dt \le 2.14825769905950$, supporting
`Papers.arxiv_1801_03055.FisherBound` and Section 5.2 (line 517) of Greenwood and Heitsch
(`arXiv:1801.03055v2`).
-/

public section

open Filter MeasureTheory

namespace Papers.arxiv_1801_03055

section MeshStepAndChunkSoundness

private lemma sukosdLambda_posM : 0 < sukosdLambda := by norm_num [sukosdLambda_def]
private lemma sukosdXi_posM : 0 < sukosdXi := by norm_num [sukosdXi_def]
private lemma sukosdSigma_posM : 0 < sukosdSigma := by norm_num [sukosdSigma_def]

/-- Validity invariant for a mesh integrator state at rational coordinate `a = st.aNum / st.aDen`.
-/
@[expose] def StateValid (st : MeshState) : Prop :=
  let a : ℝ := (st.aNum : ℝ) / st.aDen
  0 < st.aDen ∧ (-19 / 1000 : ℝ) ≤ a ∧ MemIv a st.aIv ∧
    0 < st.zA.lo ∧ MemIv (zVal a) st.zA ∧
    0 ≤ st.uA.lo ∧ MemIv (zVal a ^ (-1 / sukosdXi)) st.uA ∧
    0 ≤ st.euA.lo ∧ MemIv (Real.exp (-(zVal a ^ (-1 / sukosdXi)))) st.euA ∧
    0 ≤ st.fpA.lo ∧ MemIv (pairedShapePDF a) st.fpA ∧
    MemIv (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a) st.dfpA ∧
    0 ≤ st.m0.lo ∧ MemIv (sukosdM0 a) st.m0 ∧
    MemIv (sukosdD a) st.d ∧
    MemIv (sukosdN a) st.nA ∧
    0 ≤ st.iA.lo ∧ MemIv (sukosdFisherIntegrand1D a) st.iA ∧
    ∫ t in Set.Ioc (-19 / 1000 : ℝ) a, sukosdFisherIntegrand1D t ≤ (st.totHi : ℝ) / ivScale

/-- Unfolding equation for `StateValid`. -/
theorem StateValid_def (st : MeshState) :
    StateValid st =
      (let a : ℝ := (st.aNum : ℝ) / st.aDen
      0 < st.aDen ∧ (-19 / 1000 : ℝ) ≤ a ∧ MemIv a st.aIv ∧
        0 < st.zA.lo ∧ MemIv (zVal a) st.zA ∧
        0 ≤ st.uA.lo ∧ MemIv (zVal a ^ (-1 / sukosdXi)) st.uA ∧
        0 ≤ st.euA.lo ∧ MemIv (Real.exp (-(zVal a ^ (-1 / sukosdXi)))) st.euA ∧
        0 ≤ st.fpA.lo ∧ MemIv (pairedShapePDF a) st.fpA ∧
        MemIv (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a) st.dfpA ∧
        0 ≤ st.m0.lo ∧ MemIv (sukosdM0 a) st.m0 ∧
        MemIv (sukosdD a) st.d ∧
        MemIv (sukosdN a) st.nA ∧
        0 ≤ st.iA.lo ∧ MemIv (sukosdFisherIntegrand1D a) st.iA ∧
        ∫ t in Set.Ioc (-19 / 1000 : ℝ) a, sukosdFisherIntegrand1D t ≤
          (st.totHi : ℝ) / ivScale) := rfl

private lemma memIv_scale2 {x : ℝ} {a : Iv} (hx : MemIv x a) :
    MemIv (2 * x) ⟨2 * a.lo, 2 * a.hi⟩ := by
  rw [MemIv_def] at hx ⊢
  dsimp only
  push_cast
  simp_rw [mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hx.1 (by norm_num),
    mul_le_mul_of_nonneg_left hx.2 (by norm_num)⟩

private lemma cLam_eq : (cLam : ℝ) / ivScale = sukosdLambda := by
  rw [cLam_def, ivScale_def, sukosdLambda_def]
  norm_num

private lemma cLam_nn : (0 : ℤ) ≤ cLam := by rw [cLam_def]; norm_num

private lemma sukosdLeftEndpoint_lt_m19 : sukosdLeftEndpoint < -19 / 1000 := by
  have h := sukosdLeftEndpoint_mem_Ioo.2
  linarith

private lemma taylor2_rem_on_Icc {a b : ℝ} (hab : a < b) (ha_gt : sukosdLeftEndpoint < a)
    {ddfpBox : Iv} (hddfp : ∀ v ∈ Set.Icc a b, MemIv (gevShapePDFDeriv2 v) ddfpBox) :
    let m2 : ℤ := floorDiv (ddfpBox.lo + ddfpBox.hi) 2
    let r2 : ℤ := maxInt (m2 - ddfpBox.lo) (ddfpBox.hi - m2)
    0 ≤ r2 ∧ ∀ s ∈ Set.Icc (0 : ℝ) (b - a),
      |pairedShapePDF (a + s) - (pairedShapePDF a +
          s * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a +
          (s ^ 2 / 2) * ((m2 : ℝ) / ivScale))| ≤
        (s ^ 2 / 2) * ((r2 : ℝ) / ivScale) := by
  intro m2 r2
  have ha_mem := hddfp a ⟨le_rfl, hab.le⟩
  have hlo_hi : ddfpBox.lo ≤ ddfpBox.hi := by
    have h1 : (ddfpBox.lo : ℝ) / ivScale ≤ (ddfpBox.hi : ℝ) / ivScale := ha_mem.1.trans ha_mem.2
    exact_mod_cast (div_le_div_iff_of_pos_right ivScale_pos).mp h1
  have hr2_1 : m2 - ddfpBox.lo ≤ r2 := by dsimp [r2]; rw [maxInt_eq]; exact le_max_left _ _
  have hr2_2 : ddfpBox.hi - m2 ≤ r2 := by dsimp [r2]; rw [maxInt_eq]; exact le_max_right _ _
  have hr2_nn : 0 ≤ r2 := by linarith
  refine ⟨hr2_nn, ?_⟩
  refine taylor2_remainder_bound (f'' := gevShapePDFDeriv2) hab.le ?_ ?_ ?_
  · intro v hv
    rw [pairedShapePDF_def]
    exact hasDerivAt_gevShapePDF_of_gt_leftEndpoint sukosdXi_posM sukosdSigma_posM
      (by rw [← sukosdLeftEndpoint_def]; exact lt_of_lt_of_le ha_gt hv.1)
  · intro v hv
    exact hasDerivAt_pairedShapePDFDeriv (lt_of_lt_of_le ha_gt hv.1)
  · intro v hv
    have hv_mem := hddfp v hv
    have hlo : -((r2 : ℝ) / ivScale) ≤ (ddfpBox.lo : ℝ) / ivScale - (m2 : ℝ) / ivScale := by
      have h1 : ((m2 - ddfpBox.lo : ℤ) : ℝ) ≤ r2 := by exact_mod_cast hr2_1
      have h2 := div_le_div_of_nonneg_right h1 ivScale_pos.le
      push_cast at h2; rw [sub_div] at h2; linarith
    have hhi : (ddfpBox.hi : ℝ) / ivScale - (m2 : ℝ) / ivScale ≤ (r2 : ℝ) / ivScale := by
      have h1 : ((ddfpBox.hi - m2 : ℤ) : ℝ) ≤ r2 := by exact_mod_cast hr2_2
      have h2 := div_le_div_of_nonneg_right h1 ivScale_pos.le
      push_cast at h2; rw [sub_div] at h2; linarith
    rw [abs_le]
    constructor <;> linarith [hv_mem.1, hv_mem.2]

private lemma taylor_mNext_mem {a b : ℝ} {sc : StepConsts} {st : MeshState} {ddfpBox : Iv}
    (ha_gt : sukosdLeftEndpoint < a) (hab : a < b) (hb_eq : b - a = (sc.hNum : ℝ) / sc.hDen)
    (hsc : StepConstsValid sc)
    (hm0_lo : 0 ≤ st.m0.lo) (hm0 : MemIv (sukosdM0 a) st.m0)
    (hfpA_lo : 0 ≤ st.fpA.lo) (hfpA : MemIv (pairedShapePDF a) st.fpA)
    (hdfpA : MemIv (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a) st.dfpA)
    (hddfp : ∀ v ∈ Set.Icc a b, MemIv (gevShapePDFDeriv2 v) ddfpBox) :
    let m2 := floorDiv (ddfpBox.lo + ddfpBox.hi) 2
    let r2 := maxInt (m2 - ddfpBox.lo) (ddfpBox.hi - m2)
    let m2Iv : Iv := ⟨m2, m2⟩
    let mMain := ivAdd (ivMulNN sc.e st.m0)
      (ivAdd (ivMulNN st.fpA sc.k0) (ivAdd (ivMul st.dfpA sc.k1) (ivMul m2Iv sc.k2h)))
    let errM := ceilDiv (r2 * sc.k2h.hi) ivScale
    MemIv (sukosdM0 b) ⟨mMain.lo - errM, mMain.hi + errM⟩ := by
  intro m2 r2 m2Iv mMain errM
  rcases hsc with ⟨hsc_num, hsc_den, _, _, _, _, he_lo, he_mem, hk0_lo, hk0_mem,
    _, hk1_mem, _, _, _, hk2h_mem, _, _⟩
  set h : ℝ := (sc.hNum : ℝ) / sc.hDen
  have hh_pos : 0 < h := div_pos (by exact_mod_cast hsc_num) (by exact_mod_cast hsc_den)
  have hh_nn : 0 ≤ h := hh_pos.le
  obtain ⟨hr2_nn, hrem_bd⟩ := taylor2_rem_on_Icc hab ha_gt hddfp
  set m2r : ℝ := (m2 : ℝ) / ivScale
  set r2r : ℝ := (r2 : ℝ) / ivScale
  let R : ℝ → ℝ := fun s ↦ pairedShapePDF (a + s) - (pairedShapePDF a +
    s * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a + (s ^ 2 / 2) * m2r)
  have hR_cont : ContinuousOn R (Set.Icc 0 h) := by
    have hfp_cont : ContinuousOn (fun s ↦ pairedShapePDF (a + s)) (Set.Icc 0 h) :=
      continuousOn_pairedShapePDF_Ioi.comp (by fun_prop) fun s hs ↦ by
        change sukosdLeftEndpoint < a + s; linarith [ha_gt, hs.1]
    exact hfp_cont.sub (by fun_prop)
  have hR_int : IntervalIntegrable (fun s ↦ R s * Real.exp (-(sukosdLambda * (h - s))))
      volume 0 h :=
    (hR_cont.mul (Real.continuous_exp.comp (by fun_prop)).continuousOn).intervalIntegrable_of_Icc
      hh_nn
  have he_int : ∀ j : ℕ, IntervalIntegrable
      (fun s : ℝ ↦ s ^ j * Real.exp (-(sukosdLambda * (h - s)))) volume 0 h := fun j ↦
    (by fun_prop : Continuous fun s : ℝ ↦
      s ^ j * Real.exp (-(sukosdLambda * (h - s)))).intervalIntegrable 0 h
  have hsplit : sukosdM0 b =
      (Real.exp (-(sukosdLambda * h)) * sukosdM0 a +
        (pairedShapePDF a * stepK 0 h +
          (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a * stepK 1 h +
            m2r * (stepK 2 h / 2)))) +
      ∫ s in (0 : ℝ)..h, R s * Real.exp (-(sukosdLambda * (h - s))) := by
    rw [sukosdM0_duhamel ha_gt.le hab.le, hb_eq]
    have hcongr : (∫ s in (0 : ℝ)..h,
        Real.exp (-(sukosdLambda * (h - s))) * pairedShapePDF (a + s)) =
        ∫ s in (0 : ℝ)..h,
          ((pairedShapePDF a * (s ^ 0 * Real.exp (-(sukosdLambda * (h - s)))) +
            gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a *
              (s ^ 1 * Real.exp (-(sukosdLambda * (h - s))))) +
            (m2r / 2) * (s ^ 2 * Real.exp (-(sukosdLambda * (h - s))))) +
            R s * Real.exp (-(sukosdLambda * (h - s))) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [R]; simp only [pow_zero, one_mul, pow_one]; ring
    rw [hcongr, intervalIntegral.integral_add
      ((((he_int 0).const_mul _).add ((he_int 1).const_mul _)).add ((he_int 2).const_mul _))
      hR_int,
      intervalIntegral.integral_add
        (((he_int 0).const_mul _).add ((he_int 1).const_mul _)) ((he_int 2).const_mul _),
      intervalIntegral.integral_add ((he_int 0).const_mul _) ((he_int 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← stepK_def 0 h, ← stepK_def 1 h, ← stepK_def 2 h]
    ring
  have hmain_mem : MemIv
      (Real.exp (-(sukosdLambda * h)) * sukosdM0 a +
        (pairedShapePDF a * stepK 0 h +
          (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a * stepK 1 h +
            m2r * (stepK 2 h / 2))))
      mMain := by
    have hm2_mem : MemIv m2r m2Iv := ⟨le_rfl, le_rfl⟩
    exact memIv_add (memIv_mulNN he_lo hm0_lo he_mem hm0)
      (memIv_add (memIv_mulNN hfpA_lo hk0_lo hfpA hk0_mem)
        (memIv_add (memIv_mul hdfpA hk1_mem) (memIv_mul hm2_mem hk2h_mem)))
  have hrem_abs : |∫ s in (0 : ℝ)..h, R s * Real.exp (-(sukosdLambda * (h - s)))| ≤
      (errM : ℝ) / ivScale := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hh_nn
      (f := fun s ↦ R s * Real.exp (-(sukosdLambda * (h - s))))
      (g := fun s ↦ (r2r / 2) * (s ^ 2 * Real.exp (-(sukosdLambda * (h - s)))))
      (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hs' : s ∈ Set.Icc (0 : ℝ) (b - a) := ⟨hs.1.le, by linarith [hs.2, hb_eq]⟩
        calc |R s| * Real.exp (-(sukosdLambda * (h - s)))
            ≤ ((s ^ 2 / 2) * r2r) * Real.exp (-(sukosdLambda * (h - s))) := by
              gcongr; exact hrem_bd s hs'
          _ = (r2r / 2) * (s ^ 2 * Real.exp (-(sukosdLambda * (h - s)))) := by ring)
      ((he_int 2).const_mul (r2r / 2))
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, ← stepK_def 2 h] at hnorm
    have hk2h_nn : 0 ≤ stepK 2 h / 2 := div_nonneg (stepK_nonneg 2 hh_nn) (by norm_num)
    have hr2r_nn : 0 ≤ r2r := div_nonneg (by exact_mod_cast hr2_nn) ivScale_pos.le
    have hmul : r2r * (stepK 2 h / 2) ≤ r2r * ((sc.k2h.hi : ℝ) / ivScale) :=
      mul_le_mul_of_nonneg_left hk2h_mem.2 hr2r_nn
    have hceil := div_le_div_of_nonneg_right
      (div_le_ceilDiv (a := r2 * sc.k2h.hi) ivScale_int_pos) ivScale_pos.le
    have heq : ((r2 * sc.k2h.hi : ℤ) : ℝ) / ivScale / ivScale =
        r2r * ((sc.k2h.hi : ℝ) / ivScale) := by
      dsimp only [r2r]; push_cast; field_simp [ivScale_pos.ne']
    rw [heq] at hceil
    calc |∫ s in (0 : ℝ)..h, R s * Real.exp (-(sukosdLambda * (h - s)))|
        ≤ (r2r / 2) * stepK 2 h := hnorm
      _ = r2r * (stepK 2 h / 2) := by ring
      _ ≤ r2r * ((sc.k2h.hi : ℝ) / ivScale) := hmul
      _ ≤ (errM : ℝ) / ivScale := hceil
  have hrem_bd' := abs_le.mp hrem_abs
  rw [hsplit]
  constructor
  · have : ((mMain.lo - errM : ℤ) : ℝ) / ivScale =
        (mMain.lo : ℝ) / ivScale - (errM : ℝ) / ivScale := by push_cast; ring
    linarith [hmain_mem.1, hrem_bd'.1]
  · have : ((mMain.hi + errM : ℤ) : ℝ) / ivScale =
        (mMain.hi : ℝ) / ivScale + (errM : ℝ) / ivScale := by push_cast; ring
    linarith [hmain_mem.2, hrem_bd'.2]

private lemma taylor_dNext_mem {a b : ℝ} {sc : StepConsts} {st : MeshState} {bIv ddfpBox : Iv}
    (ha_gt : sukosdLeftEndpoint < a) (hab : a < b) (hb_eq : b - a = (sc.hNum : ℝ) / sc.hDen)
    (hsc : StepConstsValid sc) (haIv : MemIv a st.aIv) (hbIv : MemIv b bIv)
    (hm0_lo : 0 ≤ st.m0.lo) (hm0 : MemIv (sukosdM0 a) st.m0)
    (hd : MemIv (sukosdD a) st.d)
    (hfpA : MemIv (pairedShapePDF a) st.fpA)
    (hdfpA : MemIv (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a) st.dfpA)
    (hddfp : ∀ v ∈ Set.Icc a b, MemIv (gevShapePDFDeriv2 v) ddfpBox) :
    let m2 := floorDiv (ddfpBox.lo + ddfpBox.hi) 2
    let r2 := maxInt (m2 - ddfpBox.lo) (ddfpBox.hi - m2)
    let m2Iv : Iv := ⟨m2, m2⟩
    let c0 := ivSub (ivSub (ivMulC (2 * cLam) bIv) ⟨2 * ivScale, 2 * ivScale⟩)
      (ivMulC (4 * cLam) st.aIv)
    let c0Abs := ivMaxAbs c0
    let dPrev := ivMul sc.e (ivAdd st.d (ivMulNN (ivMulC (2 * cLam) sc.hIv) st.m0))
    let dTerm0 := ivMul st.fpA (ivSub (ivMul c0 sc.k0) (ivMulC (4 * cLam) sc.k1))
    let dTerm1 := ivMul st.dfpA (ivSub (ivMul c0 sc.k1) (ivMulC (4 * cLam) sc.k2))
    let dTerm2 := ivMul m2Iv (ivSub (ivMul c0 sc.k2h) (ivMulC (4 * cLam) sc.k3h))
    let errD := ceilDiv (r2 * (ceilDiv (c0Abs * sc.k2h.hi) ivScale +
      ceilDiv (4 * cLam * sc.k3h.hi) ivScale)) ivScale
    let dMain := ivAdd dTerm0 (ivAdd dTerm1 dTerm2)
    MemIv (sukosdD b) ⟨dPrev.lo + dMain.lo - errD, dPrev.hi + dMain.hi + errD⟩ := by
  intro m2 r2 m2Iv c0 c0Abs dPrev dTerm0 dTerm1 dTerm2 errD dMain
  rcases hsc with ⟨hsc_num, hsc_den, hhIv_lo, hhIv_mem, _, _, _, he_mem, _, hk0_mem,
    _, hk1_mem, _, hk2_mem, _, hk2h_mem, _, hk3h_mem⟩
  set h : ℝ := (sc.hNum : ℝ) / sc.hDen
  have hh_pos : 0 < h := div_pos (by exact_mod_cast hsc_num) (by exact_mod_cast hsc_den)
  have hh_nn : 0 ≤ h := hh_pos.le
  obtain ⟨hr2_nn, hrem_bd⟩ := taylor2_rem_on_Icc hab ha_gt hddfp
  set m2r : ℝ := (m2 : ℝ) / ivScale
  set r2r : ℝ := (r2 : ℝ) / ivScale
  set c0r : ℝ := 2 * sukosdLambda * b - 2 - 4 * sukosdLambda * a
  have hc0_mem : MemIv c0r c0 := by
    have h2 : MemIv (2 : ℝ) ⟨2 * ivScale, 2 * ivScale⟩ := by
      rw [MemIv_def]; dsimp only; push_cast
      rw [mul_div_cancel_right₀ _ ivScale_pos.ne']
      exact ⟨le_rfl, le_rfl⟩
    have h2lam : (((2 * cLam : ℤ) : ℝ) / ivScale) * b = 2 * sukosdLambda * b := by
      push_cast; rw [mul_div_assoc, cLam_eq]
    have h4lam : (((4 * cLam : ℤ) : ℝ) / ivScale) * a = 4 * sukosdLambda * a := by
      push_cast; rw [mul_div_assoc, cLam_eq]
    have hb2 := memIv_mulC (c := 2 * cLam) (by linarith [cLam_nn]) hbIv
    rw [h2lam] at hb2
    have ha4 := memIv_mulC (c := 4 * cLam) (by linarith [cLam_nn]) haIv
    rw [h4lam] at ha4
    dsimp only [c0, c0r]
    exact memIv_sub (memIv_sub hb2 h2) ha4
  let R : ℝ → ℝ := fun s ↦ pairedShapePDF (a + s) - (pairedShapePDF a +
    s * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a + (s ^ 2 / 2) * m2r)
  have hR_cont : ContinuousOn R (Set.Icc 0 h) := by
    have hfp_cont : ContinuousOn (fun s ↦ pairedShapePDF (a + s)) (Set.Icc 0 h) :=
      continuousOn_pairedShapePDF_Ioi.comp (by fun_prop) fun s hs ↦ by
        change sukosdLeftEndpoint < a + s; linarith [ha_gt, hs.1]
    exact hfp_cont.sub (by fun_prop)
  have hR_int : IntervalIntegrable (fun s ↦ (c0r - 4 * sukosdLambda * s) *
      Real.exp (-(sukosdLambda * (h - s))) * R s) volume 0 h :=
    (((by fun_prop : Continuous fun s : ℝ ↦ (c0r - 4 * sukosdLambda * s) *
      Real.exp (-(sukosdLambda * (h - s)))).continuousOn).mul hR_cont).intervalIntegrable_of_Icc
      hh_nn
  have he_int : ∀ j : ℕ, IntervalIntegrable
      (fun s : ℝ ↦ s ^ j * Real.exp (-(sukosdLambda * (h - s)))) volume 0 h := fun j ↦
    (by fun_prop : Continuous fun s : ℝ ↦
      s ^ j * Real.exp (-(sukosdLambda * (h - s)))).intervalIntegrable 0 h
  have hsplit : sukosdD b =
      (Real.exp (-(sukosdLambda * h)) * (sukosdD a + (2 * sukosdLambda * h) * sukosdM0 a) +
        (pairedShapePDF a * (c0r * stepK 0 h - 4 * sukosdLambda * stepK 1 h) +
          (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a *
              (c0r * stepK 1 h - 4 * sukosdLambda * stepK 2 h) +
            m2r * (c0r * (stepK 2 h / 2) - 4 * sukosdLambda * (stepK 3 h / 2))))) +
      ∫ s in (0 : ℝ)..h, (c0r - 4 * sukosdLambda * s) *
        Real.exp (-(sukosdLambda * (h - s))) * R s := by
    rw [sukosdD_step_eq ha_gt.le hab.le, hb_eq]
    have hcongr : (∫ s in (0 : ℝ)..h,
        (2 * sukosdLambda * b - 2 - 4 * sukosdLambda * a - 4 * sukosdLambda * s) *
          Real.exp (-(sukosdLambda * (h - s))) * pairedShapePDF (a + s)) =
        ∫ s in (0 : ℝ)..h,
          ((pairedShapePDF a * c0r * (s ^ 0 * Real.exp (-(sukosdLambda * (h - s)))) -
            pairedShapePDF a * (4 * sukosdLambda) *
              (s ^ 1 * Real.exp (-(sukosdLambda * (h - s))))) +
            (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a * c0r *
                (s ^ 1 * Real.exp (-(sukosdLambda * (h - s)))) -
              gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a * (4 * sukosdLambda) *
                (s ^ 2 * Real.exp (-(sukosdLambda * (h - s))))) +
            ((m2r * c0r / 2) * (s ^ 2 * Real.exp (-(sukosdLambda * (h - s)))) -
              (m2r * (4 * sukosdLambda) / 2) * (s ^ 3 * Real.exp (-(sukosdLambda * (h - s)))))) +
            (c0r - 4 * sukosdLambda * s) * Real.exp (-(sukosdLambda * (h - s))) * R s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [R, c0r]; simp only [pow_zero, one_mul, pow_one]; ring
    have hi0 := ((he_int 0).const_mul (pairedShapePDF a * c0r)).sub
      ((he_int 1).const_mul (pairedShapePDF a * (4 * sukosdLambda)))
    have hi1 := ((he_int 1).const_mul
        (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a * c0r)).sub
      ((he_int 2).const_mul
        (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a * (4 * sukosdLambda)))
    have hi2 := ((he_int 2).const_mul (m2r * c0r / 2)).sub
      ((he_int 3).const_mul (m2r * (4 * sukosdLambda) / 2))
    rw [hcongr, intervalIntegral.integral_add ((hi0.add hi1).add hi2) hR_int,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_sub ((he_int 0).const_mul _) ((he_int 1).const_mul _),
      intervalIntegral.integral_sub ((he_int 1).const_mul _) ((he_int 2).const_mul _),
      intervalIntegral.integral_sub ((he_int 2).const_mul _) ((he_int 3).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← stepK_def 0 h, ← stepK_def 1 h, ← stepK_def 2 h, ← stepK_def 3 h]
    ring
  have hdPrev_mem : MemIv
      (Real.exp (-(sukosdLambda * h)) * (sukosdD a + (2 * sukosdLambda * h) * sukosdM0 a))
      dPrev := by
    have h2lam_h : MemIv (2 * sukosdLambda * h) (ivMulC (2 * cLam) sc.hIv) := by
      have h2lam : (((2 * cLam : ℤ) : ℝ) / ivScale) * h = 2 * sukosdLambda * h := by
        push_cast; rw [mul_div_assoc, cLam_eq]
      have hm := memIv_mulC (c := 2 * cLam) (by linarith [cLam_nn]) hhIv_mem
      rwa [h2lam] at hm
    have h2lam_lo : 0 ≤ (ivMulC (2 * cLam) sc.hIv).lo :=
      ivMulC_nonneg_lo (by linarith [cLam_nn]) hhIv_lo
    exact memIv_mul he_mem
      (memIv_add hd (memIv_mulNN h2lam_lo hm0_lo h2lam_h hm0))
  have hdMain_mem : MemIv
      (pairedShapePDF a * (c0r * stepK 0 h - 4 * sukosdLambda * stepK 1 h) +
        (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a *
            (c0r * stepK 1 h - 4 * sukosdLambda * stepK 2 h) +
          m2r * (c0r * (stepK 2 h / 2) - 4 * sukosdLambda * (stepK 3 h / 2))))
      dMain := by
    have h4lam_eq : ∀ y : ℝ, (((4 * cLam : ℤ) : ℝ) / ivScale) * y = 4 * sukosdLambda * y :=
      fun y ↦ by push_cast; rw [mul_div_assoc, cLam_eq]
    have ht0 : MemIv (pairedShapePDF a * (c0r * stepK 0 h - 4 * sukosdLambda * stepK 1 h))
        dTerm0 := by
      have hk := memIv_mulC (c := 4 * cLam) (by linarith [cLam_nn]) hk1_mem
      rw [h4lam_eq] at hk
      exact memIv_mul hfpA (memIv_sub (memIv_mul hc0_mem hk0_mem) hk)
    have ht1 : MemIv (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu a *
        (c0r * stepK 1 h - 4 * sukosdLambda * stepK 2 h)) dTerm1 := by
      have hk := memIv_mulC (c := 4 * cLam) (by linarith [cLam_nn]) hk2_mem
      rw [h4lam_eq] at hk
      exact memIv_mul hdfpA (memIv_sub (memIv_mul hc0_mem hk1_mem) hk)
    have ht2 : MemIv (m2r * (c0r * (stepK 2 h / 2) - 4 * sukosdLambda * (stepK 3 h / 2)))
        dTerm2 := by
      have hk := memIv_mulC (c := 4 * cLam) (by linarith [cLam_nn]) hk3h_mem
      rw [h4lam_eq] at hk
      exact memIv_mul (⟨le_rfl, le_rfl⟩ : MemIv m2r m2Iv)
        (memIv_sub (memIv_mul hc0_mem hk2h_mem) hk)
    exact memIv_add ht0 (memIv_add ht1 ht2)
  have hrem_abs : |∫ s in (0 : ℝ)..h, (c0r - 4 * sukosdLambda * s) *
      Real.exp (-(sukosdLambda * (h - s))) * R s| ≤ (errD : ℝ) / ivScale := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hh_nn
      (f := fun s ↦ (c0r - 4 * sukosdLambda * s) * Real.exp (-(sukosdLambda * (h - s))) * R s)
      (g := fun s ↦ (r2r * |c0r| / 2) * (s ^ 2 * Real.exp (-(sukosdLambda * (h - s)))) +
        (r2r * (4 * sukosdLambda) / 2) * (s ^ 3 * Real.exp (-(sukosdLambda * (h - s)))))
      (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hs' : s ∈ Set.Icc (0 : ℝ) (b - a) := ⟨hs.1.le, by linarith [hs.2, hb_eq]⟩
        have hlin : |c0r - 4 * sukosdLambda * s| ≤ |c0r| + 4 * sukosdLambda * s := by
          calc |c0r - 4 * sukosdLambda * s| ≤ |c0r| + |4 * sukosdLambda * s| := abs_sub _ _
            _ = |c0r| + 4 * sukosdLambda * s := by
                rw [abs_of_nonneg (mul_nonneg (by positivity [sukosdLambda_posM]) hs.1.le)]
        have hR_bd := hrem_bd s hs'
        have h1 : |c0r - 4 * sukosdLambda * s| * Real.exp (-(sukosdLambda * (h - s))) * |R s| ≤
            (|c0r| + 4 * sukosdLambda * s) * Real.exp (-(sukosdLambda * (h - s))) *
              ((s ^ 2 / 2) * r2r) := by
          have hexp_nn : 0 ≤ Real.exp (-(sukosdLambda * (h - s))) := (Real.exp_pos _).le
          have hpre_nn : 0 ≤ (|c0r| + 4 * sukosdLambda * s) *
              Real.exp (-(sukosdLambda * (h - s))) :=
            mul_nonneg (add_nonneg (abs_nonneg _)
              (mul_nonneg (by positivity [sukosdLambda_posM]) hs.1.le)) hexp_nn
          gcongr
        refine h1.trans_eq ?_
        ring)
      (((he_int 2).const_mul _).add ((he_int 3).const_mul _))
    rw [Real.norm_eq_abs, intervalIntegral.integral_add ((he_int 2).const_mul _)
      ((he_int 3).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← stepK_def 2 h, ← stepK_def 3 h] at hnorm
    have hc0Abs := ivMaxAbs_bound hc0_mem
    have hk2h_nn : 0 ≤ stepK 2 h / 2 := div_nonneg (stepK_nonneg 2 hh_nn) (by norm_num)
    have hk3h_nn : 0 ≤ stepK 3 h / 2 := div_nonneg (stepK_nonneg 3 hh_nn) (by norm_num)
    have hr2r_nn : 0 ≤ r2r := div_nonneg (by exact_mod_cast hr2_nn) ivScale_pos.le
    have hterm_a : |c0r| * (stepK 2 h / 2) ≤
        (ceilDiv (c0Abs * sc.k2h.hi) ivScale : ℝ) / ivScale := by
      have hmul : |c0r| * (stepK 2 h / 2) ≤
          ((c0Abs : ℝ) / ivScale) * ((sc.k2h.hi : ℝ) / ivScale) :=
        mul_le_mul hc0Abs hk2h_mem.2 hk2h_nn (div_nonneg (by
          dsimp [c0Abs]; rw [ivMaxAbs_def, maxInt_eq]
          exact_mod_cast le_max_of_le_left (Int.natCast_nonneg _)) ivScale_pos.le)
      have hceil := div_le_div_of_nonneg_right
        (div_le_ceilDiv (a := c0Abs * sc.k2h.hi) ivScale_int_pos) ivScale_pos.le
      rw [show ((c0Abs * sc.k2h.hi : ℤ) : ℝ) / ivScale / ivScale =
          ((c0Abs : ℝ) / ivScale) * ((sc.k2h.hi : ℝ) / ivScale) by
        push_cast; field_simp [ivScale_pos.ne']] at hceil
      exact hmul.trans hceil
    have hterm_b : 4 * sukosdLambda * (stepK 3 h / 2) ≤
        (ceilDiv (4 * cLam * sc.k3h.hi) ivScale : ℝ) / ivScale := by
      have h4lam : 4 * sukosdLambda = ((4 * cLam : ℤ) : ℝ) / ivScale := by
        push_cast; rw [mul_div_assoc, cLam_eq]
      have hmul : 4 * sukosdLambda * (stepK 3 h / 2) ≤
          (((4 * cLam : ℤ) : ℝ) / ivScale) * ((sc.k3h.hi : ℝ) / ivScale) := by
        rw [← h4lam]; exact mul_le_mul_of_nonneg_left hk3h_mem.2 (by positivity [sukosdLambda_posM])
      have hceil := div_le_div_of_nonneg_right
        (div_le_ceilDiv (a := 4 * cLam * sc.k3h.hi) ivScale_int_pos) ivScale_pos.le
      rw [show ((4 * cLam * sc.k3h.hi : ℤ) : ℝ) / ivScale / ivScale =
          (((4 * cLam : ℤ) : ℝ) / ivScale) * ((sc.k3h.hi : ℝ) / ivScale) by
        push_cast; field_simp [ivScale_pos.ne']] at hceil
      exact hmul.trans hceil
    have hsum_bd : r2r * (|c0r| * (stepK 2 h / 2) + 4 * sukosdLambda * (stepK 3 h / 2)) ≤
        r2r * (((ceilDiv (c0Abs * sc.k2h.hi) ivScale +
          ceilDiv (4 * cLam * sc.k3h.hi) ivScale : ℤ) : ℝ) / ivScale) := by
      refine mul_le_mul_of_nonneg_left ?_ hr2r_nn
      push_cast; rw [add_div]; exact add_le_add hterm_a hterm_b
    have hceil_d := div_le_div_of_nonneg_right
      (div_le_ceilDiv (a := r2 * (ceilDiv (c0Abs * sc.k2h.hi) ivScale +
        ceilDiv (4 * cLam * sc.k3h.hi) ivScale)) ivScale_int_pos) ivScale_pos.le
    rw [show ((r2 * (ceilDiv (c0Abs * sc.k2h.hi) ivScale +
        ceilDiv (4 * cLam * sc.k3h.hi) ivScale) : ℤ) : ℝ) / ivScale / ivScale =
        r2r * (((ceilDiv (c0Abs * sc.k2h.hi) ivScale +
          ceilDiv (4 * cLam * sc.k3h.hi) ivScale : ℤ) : ℝ) / ivScale) by
      dsimp only [r2r]; push_cast; field_simp [ivScale_pos.ne']] at hceil_d
    calc |∫ s in (0 : ℝ)..h, (c0r - 4 * sukosdLambda * s) *
          Real.exp (-(sukosdLambda * (h - s))) * R s|
        ≤ (r2r * |c0r| / 2) * stepK 2 h + (r2r * (4 * sukosdLambda) / 2) * stepK 3 h := hnorm
      _ = r2r * (|c0r| * (stepK 2 h / 2) + 4 * sukosdLambda * (stepK 3 h / 2)) := by ring
      _ ≤ (errD : ℝ) / ivScale := hsum_bd.trans hceil_d
  have hcomb := memIv_add hdPrev_mem hdMain_mem
  have hrem_bd' := abs_le.mp hrem_abs
  rw [hsplit]
  constructor
  · have : ((dPrev.lo + dMain.lo - errD : ℤ) : ℝ) / ivScale =
        ((ivAdd dPrev dMain).lo : ℝ) / ivScale - (errD : ℝ) / ivScale := by
      rw [ivAdd_def]; dsimp only; push_cast; ring
    linarith [hcomb.1, hrem_bd'.1]
  · have : ((dPrev.hi + dMain.hi + errD : ℤ) : ℝ) / ivScale =
        ((ivAdd dPrev dMain).hi : ℝ) / ivScale + (errD : ℝ) / ivScale := by
      rw [ivAdd_def]; dsimp only; push_cast; ring
    linarith [hcomb.2, hrem_bd'.2]

private lemma step2_tot_increment_le {a b : ℝ} {sc : StepConsts} {st : MeshState}
    {bIv fpBox dfpBox mNext nB iB : Iv}
    (ha_gt : sukosdLeftEndpoint < a) (hab : a < b) (hb_eq : b - a = (sc.hNum : ℝ) / sc.hDen)
    (hsc : StepConstsValid sc) (haIv : MemIv a st.aIv) (hbIv : MemIv b bIv)
    (hm0_lo : 0 ≤ st.m0.lo) (hm0 : MemIv (sukosdM0 a) st.m0)
    (hd_nA : MemIv (sukosdN a) st.nA)
    (hiA : MemIv (sukosdFisherIntegrand1D a) st.iA)
    (hmNext : MemIv (sukosdM0 b) mNext) (hnB : MemIv (sukosdN b) nB)
    (hiB : MemIv (sukosdFisherIntegrand1D b) iB)
    (hfpBox_lo : 0 ≤ fpBox.lo)
    (hfpBox : ∀ v ∈ Set.Icc a b, MemIv (pairedShapePDF v) fpBox)
    (hdfpBox : ∀ v ∈ Set.Icc a b,
      MemIv (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) dfpBox) :
    let m0Coarse := ivUnion st.m0 (ivAdd (ivMulNN sc.e st.m0) (ivMulNN sc.k0 fpBox))
    let m0pCoarse := ivSub fpBox (ivMulC cLam m0Coarse)
    let m0Hull := ivUnion (ivAdd st.m0 (ivMul sc.hHalf m0pCoarse))
      (ivSub mNext (ivMul sc.hHalf m0pCoarse))
    ∀ {m0Ab nAb rBox sqDiv : Iv},
      ivInter m0Coarse m0Hull = some m0Ab →
      let m0pBox := ivSub fpBox (ivMulC cLam m0Ab)
      let tBox : Iv := ⟨st.aIv.lo, bIv.hi⟩
      let vfpBox := ivMul ⟨2 * tBox.lo, 2 * tBox.hi⟩ dfpBox
      let gBox := ivAdd vfpBox (ivMulC (2 * cLam) m0Ab)
      let nCoarse := ivUnion st.nA (ivAdd (ivMul sc.e st.nA) (ivMul sc.k0 gBox))
      let npCoarse := ivSub gBox (ivMulC cLam nCoarse)
      let nHull := ivUnion (ivAdd st.nA (ivMul sc.hHalf npCoarse))
        (ivSub nB (ivMul sc.hHalf npCoarse))
      ivInter nCoarse nHull = some nAb →
      let npBox := ivSub gBox (ivMulC cLam nAb)
      ivDivPos nAb m0Ab = some rBox →
      ivDivPos (ivSq nAb) m0Ab = some sqDiv →
      let ipBox := ivMulC cLam (ivMul rBox
        (ivSub ⟨2 * npBox.lo, 2 * npBox.hi⟩ (ivMul rBox m0pBox)))
      let trapHi := ceilDiv (sc.hIv.hi * (st.iA.hi + iB.hi)) (2 * ivScale) +
        ceilDiv ((ivSq sc.hIv).hi * (ipBox.hi - ipBox.lo)) (8 * ivScale)
      let box0Hi := ceilDiv (sc.hIv.hi * (ivMulC cLam sqDiv).hi) ivScale
      ∫ t in Set.Ioc a b, sukosdFisherIntegrand1D t ≤
        (minInt trapHi box0Hi : ℝ) / ivScale := by
  intro m0Coarse m0pCoarse m0Hull m0Ab nAb rBox sqDiv hm0Ab m0pBox tBox vfpBox gBox
    nCoarse npCoarse nHull hnAb npBox hrBox hsqDiv ipBox trapHi box0Hi
  rcases hsc with ⟨hsc_num, hsc_den, hhIv_lo, hhIv_mem, _, hhHalf_mem, he_lo, he_mem,
    hk0_lo, hk0_mem, _, _, _, _, _, _, _, _⟩
  set h : ℝ := (sc.hNum : ℝ) / sc.hDen
  have hh_pos : 0 < h := div_pos (by exact_mod_cast hsc_num) (by exact_mod_cast hsc_den)
  have hm0_coarse : ∀ t ∈ Set.Icc a b, MemIv (sukosdM0 t) m0Coarse := by
    refine memIv_ode_coarseNN hab he_lo hm0_lo hk0_lo hfpBox_lo
      (continuousOn_pairedShapePDF_Ioi.mono fun v hv ↦ lt_of_lt_of_le ha_gt hv.1)
      (fun t ht ↦ sukosdM0_duhamel ha_gt.le ht.1) hm0 hfpBox
      (by simpa [hb_eq] using he_mem) (by simpa [hb_eq] using hk0_mem)
  have hm0p_coarse : ∀ t ∈ Set.Icc a b,
      MemIv (pairedShapePDF t - sukosdLambda * sukosdM0 t) m0pCoarse := fun t ht ↦
    memIv_sub (hfpBox t ht) (by simpa [cLam_eq] using memIv_mulC cLam_nn (hm0_coarse t ht))
  have hm0_hull : ∀ t ∈ Set.Icc a b, MemIv (sukosdM0 t) m0Hull :=
    memIv_midpoint_hull_mvt hab.le
      (fun t ht ↦ hasDerivAt_sukosdM0 (lt_of_lt_of_le ha_gt ht.1))
      hm0 hmNext hm0p_coarse (fun δ hδ ↦ hhHalf_mem δ ⟨hδ.1, by linarith [hδ.2, hb_eq]⟩)
  have hm0_ab : ∀ t ∈ Set.Icc a b, MemIv (sukosdM0 t) m0Ab := fun t ht ↦
    memIv_inter (hm0_coarse t ht) (hm0_hull t ht) hm0Ab
  have hm0p_ab : ∀ t ∈ Set.Icc a b,
      MemIv (pairedShapePDF t - sukosdLambda * sukosdM0 t) m0pBox := fun t ht ↦
    memIv_sub (hfpBox t ht) (by simpa [cLam_eq] using memIv_mulC cLam_nn (hm0_ab t ht))
  let g : ℝ → ℝ := fun t ↦ 2 * t * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu t +
    2 * sukosdLambda * sukosdM0 t
  have hg_mem : ∀ t ∈ Set.Icc a b, MemIv (g t) gBox := fun t ht ↦ by
    have ht_box : MemIv t tBox := ⟨haIv.1.trans ht.1, ht.2.trans hbIv.2⟩
    have hvfp : MemIv (2 * t * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu t) vfpBox :=
      memIv_mul (memIv_scale2 ht_box) (hdfpBox t ht)
    have h2lam : (((2 * cLam : ℤ) : ℝ) / ivScale) * sukosdM0 t = 2 * sukosdLambda * sukosdM0 t := by
      push_cast; rw [mul_div_assoc, cLam_eq]
    have h2m := memIv_mulC (c := 2 * cLam) (by linarith [cLam_nn]) (hm0_ab t ht)
    rw [h2lam] at h2m
    exact memIv_add hvfp h2m
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    have hm0_cont : ContinuousOn sukosdM0 (Set.Icc a b) := fun t ht ↦
      (hasDerivAt_sukosdM0 (lt_of_lt_of_le ha_gt ht.1)).continuousAt.continuousWithinAt
    have hdfp_cont : ContinuousOn (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu) (Set.Icc a b) :=
      continuousOn_pairedShapePDFDeriv_Ioi.mono fun (v : ℝ) (hv : v ∈ Set.Icc a b) ↦
        lt_of_lt_of_le ha_gt hv.1
    exact ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t).continuousOn.mul hdfp_cont).add
      (continuousOn_const.mul hm0_cont)
  have hn_coarse : ∀ t ∈ Set.Icc a b, MemIv (sukosdN t) nCoarse :=
    memIv_ode_coarse hab hg_cont (fun t ht ↦ sukosdN_duhamel ha_gt ht.1) hd_nA hg_mem
      (by simpa [hb_eq] using he_mem) (by simpa [hb_eq] using hk0_mem)
  have hnp_coarse : ∀ t ∈ Set.Icc a b,
      MemIv (g t - sukosdLambda * sukosdN t) npCoarse := fun t ht ↦
    memIv_sub (hg_mem t ht) (by simpa [cLam_eq] using memIv_mulC cLam_nn (hn_coarse t ht))
  have hn_hull : ∀ t ∈ Set.Icc a b, MemIv (sukosdN t) nHull :=
    memIv_midpoint_hull_mvt hab.le
      (fun t ht ↦ hasDerivAt_sukosdN (lt_of_lt_of_le ha_gt ht.1))
      hd_nA hnB hnp_coarse (fun δ hδ ↦ hhHalf_mem δ ⟨hδ.1, by linarith [hδ.2, hb_eq]⟩)
  have hn_ab : ∀ t ∈ Set.Icc a b, MemIv (sukosdN t) nAb := fun t ht ↦
    memIv_inter (hn_coarse t ht) (hn_hull t ht) hnAb
  have hnp_ab : ∀ t ∈ Set.Icc a b, MemIv (g t - sukosdLambda * sukosdN t) npBox := fun t ht ↦
    memIv_sub (hg_mem t ht) (by simpa [cLam_eq] using memIv_mulC cLam_nn (hn_ab t ht))
  have hint_ab : IntegrableOn sukosdFisherIntegrand1D (Set.Ioc a b) :=
    integrableOn_sukosdFisherIntegrand1D_Ioc ha_gt hab.le
  have hbox0_le : ∫ t in Set.Ioc a b, sukosdFisherIntegrand1D t ≤ (box0Hi : ℝ) / ivScale := by
    set U : ℝ := ((ivMulC cLam sqDiv).hi : ℝ) / ivScale
    have hpt : ∀ t ∈ Set.Ioc a b, sukosdFisherIntegrand1D t ≤ U := fun t ht ↦ by
      have ht' : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
      have hm0_pos : 0 < sukosdM0 t := sukosdM0_pos_of_gt (lt_trans ha_gt ht.1)
      have hsq : MemIv (sukosdN t ^ 2 / sukosdM0 t) sqDiv :=
        (memIv_divPos (memIv_sq (hn_ab t ht')) (hm0_ab t ht') hsqDiv).2
      have hlam_sq : MemIv (sukosdLambda * (sukosdN t ^ 2 / sukosdM0 t)) (ivMulC cLam sqDiv) := by
        simpa [cLam_eq] using memIv_mulC cLam_nn hsq
      rw [sukosdFisherIntegrand1D_def]
      simp only [hm0_pos, ↓reduceIte]
      rw [mul_div_assoc]
      exact hlam_sq.2
    have hconst : (∫ _ in Set.Ioc a b, U) = (b - a) * U := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
    have hmono : (∫ t in Set.Ioc a b, sukosdFisherIntegrand1D t) ≤ (b - a) * U := by
      rw [← hconst]
      exact setIntegral_mono_on hint_ab
        (integrableOn_const (C := U) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioc hpt
    have hU_nn : 0 ≤ U := (sukosdFisherIntegrand1D_nonneg b).trans (hpt b ⟨hab, le_rfl⟩)
    have hh_le : b - a ≤ (sc.hIv.hi : ℝ) / ivScale := by rw [hb_eq]; exact hhIv_mem.2
    have hmul : (b - a) * U ≤ ((sc.hIv.hi : ℝ) / ivScale) * U :=
      mul_le_mul_of_nonneg_right hh_le hU_nn
    have hceil := div_le_div_of_nonneg_right
      (div_le_ceilDiv (a := sc.hIv.hi * (ivMulC cLam sqDiv).hi) ivScale_int_pos) ivScale_pos.le
    rw [show ((sc.hIv.hi * (ivMulC cLam sqDiv).hi : ℤ) : ℝ) / ivScale / ivScale =
        ((sc.hIv.hi : ℝ) / ivScale) * U by
      dsimp only [U]; push_cast; field_simp [ivScale_pos.ne']] at hceil
    exact hmono.trans (hmul.trans hceil)
  have htrap_le : ∫ t in Set.Ioc a b, sukosdFisherIntegrand1D t ≤ (trapHi : ℝ) / ivScale := by
    let ip : ℝ → ℝ := fun t ↦ sukosdLambda * (sukosdN t / sukosdM0 t) *
      (2 * (g t - sukosdLambda * sukosdN t) -
        (sukosdN t / sukosdM0 t) * (pairedShapePDF t - sukosdLambda * sukosdM0 t))
    have hip_mem : ∀ t ∈ Set.Icc a b, MemIv (ip t) ipBox := fun t ht ↦ by
      have hr : MemIv (sukosdN t / sukosdM0 t) rBox :=
        (memIv_divPos (hn_ab t ht) (hm0_ab t ht) hrBox).2
      simpa [cLam_eq, ip, mul_assoc] using memIv_mulC cLam_nn
        (memIv_mul hr (memIv_sub (memIv_scale2 (hnp_ab t ht)) (memIv_mul hr (hm0p_ab t ht))))
    have htrap := trapezoid_bound_of_deriv_memIcc hab
      (L := (ipBox.lo : ℝ) / ivScale) (U := (ipBox.hi : ℝ) / ivScale)
      (fun t ht ↦ hasDerivAt_sukosdFisherIntegrand1D (lt_of_lt_of_le ha_gt ht.1))
      (fun t ht ↦ hip_mem t ht)
    rw [intervalIntegral.integral_of_le hab.le] at htrap
    have hiAB_nn : 0 ≤ sukosdFisherIntegrand1D a + sukosdFisherIntegrand1D b :=
      add_nonneg (sukosdFisherIntegrand1D_nonneg a) (sukosdFisherIntegrand1D_nonneg b)
    have hiAB_le : sukosdFisherIntegrand1D a + sukosdFisherIntegrand1D b ≤
        ((st.iA.hi + iB.hi : ℤ) : ℝ) / ivScale := by
      push_cast; rw [add_div]; exact add_le_add hiA.2 hiB.2
    have hh_le : b - a ≤ (sc.hIv.hi : ℝ) / ivScale := by rw [hb_eq]; exact hhIv_mem.2
    have hschi_nn : (0 : ℝ) ≤ (sc.hIv.hi : ℝ) / ivScale := (sub_pos.mpr hab).le.trans hh_le
    have ht1 : ((b - a) / 2) * (sukosdFisherIntegrand1D a + sukosdFisherIntegrand1D b) ≤
        (ceilDiv (sc.hIv.hi * (st.iA.hi + iB.hi)) (2 * ivScale) : ℝ) / ivScale := by
      have hh_half_le : (b - a) / 2 ≤ (sc.hIv.hi : ℝ) / ivScale / 2 :=
        div_le_div_of_nonneg_right hh_le (by norm_num)
      have hm := mul_le_mul hh_half_le hiAB_le hiAB_nn (div_nonneg hschi_nn (by norm_num))
      have hceil := div_le_div_of_nonneg_right
        (div_le_ceilDiv (a := sc.hIv.hi * (st.iA.hi + iB.hi)) (b := 2 * ivScale)
          (mul_pos (by decide) ivScale_int_pos)) ivScale_pos.le
      rw [show ((sc.hIv.hi * (st.iA.hi + iB.hi) : ℤ) : ℝ) / ((2 * ivScale : ℤ) : ℝ) / ivScale =
          ((sc.hIv.hi : ℝ) / ivScale / 2) * (((st.iA.hi + iB.hi : ℤ) : ℝ) / ivScale) by
        push_cast; field_simp [ivScale_pos.ne']] at hceil
      exact hm.trans hceil
    have hUL_nn : 0 ≤ (ipBox.hi : ℝ) / ivScale - (ipBox.lo : ℝ) / ivScale := by
      have ha_ip := hip_mem a ⟨le_rfl, hab.le⟩
      linarith [ha_ip.1, ha_ip.2]
    have hsq_mem := memIv_sq hhIv_mem
    have hh2_le : (b - a) ^ 2 ≤ ((ivSq sc.hIv).hi : ℝ) / ivScale := by
      rw [hb_eq]; exact hsq_mem.2
    have ht2 : ((b - a) ^ 2 / 8) * ((ipBox.hi : ℝ) / ivScale - (ipBox.lo : ℝ) / ivScale) ≤
        (ceilDiv ((ivSq sc.hIv).hi * (ipBox.hi - ipBox.lo)) (8 * ivScale) : ℝ) / ivScale := by
      have hsub_eq : (ipBox.hi : ℝ) / ivScale - (ipBox.lo : ℝ) / ivScale =
          ((ipBox.hi - ipBox.lo : ℤ) : ℝ) / ivScale := by push_cast; ring
      have hsq_hi_nn : 0 ≤ ((ivSq sc.hIv).hi : ℝ) / ivScale := (sq_nonneg (b - a)).trans hh2_le
      have hh2_div_le : (b - a) ^ 2 / 8 ≤ ((ivSq sc.hIv).hi : ℝ) / ivScale / 8 :=
        div_le_div_of_nonneg_right hh2_le (by norm_num)
      have hm := mul_le_mul hh2_div_le hsub_eq.le hUL_nn (div_nonneg hsq_hi_nn (by norm_num))
      have hceil := div_le_div_of_nonneg_right
        (div_le_ceilDiv (a := (ivSq sc.hIv).hi * (ipBox.hi - ipBox.lo)) (b := 8 * ivScale)
          (mul_pos (by decide) ivScale_int_pos)) ivScale_pos.le
      rw [show (((ivSq sc.hIv).hi * (ipBox.hi - ipBox.lo) : ℤ) : ℝ) /
          ((8 * ivScale : ℤ) : ℝ) / ivScale =
          (((ivSq sc.hIv).hi : ℝ) / ivScale / 8) *
            (((ipBox.hi - ipBox.lo : ℤ) : ℝ) / ivScale) by
        push_cast; field_simp [ivScale_pos.ne']] at hceil
      exact hm.trans hceil
    calc ∫ t in Set.Ioc a b, sukosdFisherIntegrand1D t
        ≤ ((b - a) / 2) * (sukosdFisherIntegrand1D a + sukosdFisherIntegrand1D b) +
            ((b - a) ^ 2 / 8) * ((ipBox.hi : ℝ) / ivScale - (ipBox.lo : ℝ) / ivScale) := htrap
      _ ≤ (trapHi : ℝ) / ivScale := by
          dsimp only [trapHi]; push_cast; rw [add_div]; exact add_le_add ht1 ht2
  rw [minInt_eq]
  by_cases htb : trapHi ≤ box0Hi
  · rw [min_eq_left htb]; exact htrap_le
  · rw [min_eq_right (le_of_not_ge htb)]; exact hbox0_le

/-- Single-step preservation of `StateValid` under `step2 sc`. -/
theorem step2_valid {sc : StepConsts} {st st' : MeshState} (hden : st.aDen = sc.hDen)
    (hsc : StepConstsValid sc) (hst : StateValid st) (hstep : step2 sc st = some st') :
    StateValid st' := by
  rcases hst with ⟨haDen, ham19, haIv, hzA_lo, hzA, huA_lo, huA, heuA_lo, heuA,
    hfpA_lo, hfpA, hdfpA, hm0_lo, hm0, hd, hnA, hiA_lo, hiA, htot⟩
  set a : ℝ := (st.aNum : ℝ) / st.aDen
  have ha_gt : sukosdLeftEndpoint < a := lt_of_lt_of_le sukosdLeftEndpoint_lt_m19 ham19
  rw [step2_def] at hstep
  dsimp only at hstep
  cases hpt : ivFpPt (st.aNum + sc.hNum) st.aDen with
  | none => simp only [hpt] at hstep; cases hstep
  | some pt =>
      rcases pt with ⟨zB, uB, euB, fpB, dfpB⟩
      simp only [hpt] at hstep
      split_ifs at hstep with hcond
      · simp only [Bool.and_eq_true, bltInt_iff, bleInt_iff] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨_, hz_le⟩, huB_lo⟩, hu_le⟩, _⟩, heu_le⟩, _⟩
        set bNum := st.aNum + sc.hNum
        set bDen := st.aDen
        set b : ℝ := (bNum : ℝ) / bDen
        set bIv := ivFromRat bNum bDen
        have hbIv : MemIv b bIv := memIv_ivFromRat haDen
        have hb_eq : b - a = (sc.hNum : ℝ) / sc.hDen := by
          have hden' : st.aDen = sc.hDen := hden
          dsimp only [b, a, bNum, bDen]
          rw [hden']
          push_cast; ring
        have hh_pos : 0 < (sc.hNum : ℝ) / sc.hDen :=
          div_pos (by exact_mod_cast hsc.1) (by exact_mod_cast hsc.2.1)
        have hab : a < b := by linarith
        have hm19_b : (-19 / 1000 : ℝ) ≤ b := ham19.trans hab.le
        obtain ⟨hb_gt, hzB_lo, hzB, huB_lo0, huB, heuB_lo, heuB, hfpB_lo, hfpB, hdfpB⟩ :=
          memIv_ivFpPt haDen hpt
        cases hdfpDiv : ivDivPos (ivSub ⟨uB.lo, st.uA.hi⟩ ivXiP1)
            (ivMulC cSig ⟨st.zA.lo, zB.hi⟩) with
        | none => simp only [hdfpDiv] at hstep; cases hstep
        | some dfpDiv =>
            simp only [hdfpDiv] at hstep
            cases hddfpDiv : ivDivPos (ivAdd (ivSq (ivSub ⟨uB.lo, st.uA.hi⟩ ivUStar)) ivQMin)
                (ivSq (ivMulC cSig ⟨st.zA.lo, zB.hi⟩)) with
            | none => simp only [hddfpDiv] at hstep; cases hstep
            | some ddfpDiv =>
                simp only [hddfpDiv] at hstep
                have hbox := memIv_fp_dfp_ddfp_box hab.le ha_gt hzA_lo hz_le huB_lo hu_le heuA_lo
                  heu_le hzA hzB huA huB heuA heuB hdfpDiv hddfpDiv
                dsimp only at hbox
                set uzBox : Iv :=
                  ⟨floorDiv (uB.lo * ivScale) zB.hi, ceilDiv (st.uA.hi * ivScale) st.zA.lo⟩
                set fpBox := ivMulNN ivInvSig (ivMulNN uzBox ⟨st.euA.lo, euB.hi⟩)
                set dfpBox := ivMul fpBox dfpDiv
                set ddfpBox := ivMul fpBox ddfpDiv
                set m2 := floorDiv (ddfpBox.lo + ddfpBox.hi) 2
                set r2 := maxInt (m2 - ddfpBox.lo) (ddfpBox.hi - m2)
                set m2Iv : Iv := ⟨m2, m2⟩
                set mMain := ivAdd (ivMulNN sc.e st.m0)
                  (ivAdd (ivMulNN st.fpA sc.k0)
                    (ivAdd (ivMul st.dfpA sc.k1) (ivMul m2Iv sc.k2h)))
                set errM := ceilDiv (r2 * sc.k2h.hi) ivScale
                set mNext : Iv := ⟨mMain.lo - errM, mMain.hi + errM⟩
                set c0 := ivSub (ivSub (ivMulC (2 * cLam) bIv) ⟨2 * ivScale, 2 * ivScale⟩)
                  (ivMulC (4 * cLam) st.aIv)
                set c0Abs := ivMaxAbs c0
                set dPrev := ivMul sc.e (ivAdd st.d (ivMulNN (ivMulC (2 * cLam) sc.hIv) st.m0))
                set dTerm0 := ivMul st.fpA (ivSub (ivMul c0 sc.k0) (ivMulC (4 * cLam) sc.k1))
                set dTerm1 := ivMul st.dfpA (ivSub (ivMul c0 sc.k1) (ivMulC (4 * cLam) sc.k2))
                set dTerm2 := ivMul m2Iv (ivSub (ivMul c0 sc.k2h) (ivMulC (4 * cLam) sc.k3h))
                set errD := ceilDiv (r2 * (ceilDiv (c0Abs * sc.k2h.hi) ivScale +
                  ceilDiv (4 * cLam * sc.k3h.hi) ivScale)) ivScale
                set dMain := ivAdd dTerm0 (ivAdd dTerm1 dTerm2)
                set dNext : Iv := ⟨dPrev.lo + dMain.lo - errD, dPrev.hi + dMain.hi + errD⟩
                set nB := ivAdd (ivMul ⟨2 * bIv.lo, 2 * bIv.hi⟩ fpB) dNext
                have hmNext : MemIv (sukosdM0 b) mNext :=
                  taylor_mNext_mem ha_gt hab hb_eq hsc hm0_lo hm0 hfpA_lo hfpA hdfpA
                    (fun v hv ↦ (hbox.2 v hv).2.2)
                have hdNext : MemIv (sukosdD b) dNext :=
                  taylor_dNext_mem ha_gt hab hb_eq hsc haIv hbIv hm0_lo hm0 hd hfpA hdfpA
                    (fun v hv ↦ (hbox.2 v hv).2.2)
                have hnB : MemIv (sukosdN b) nB := by
                  rw [sukosdN_def]
                  exact memIv_add (memIv_mul (memIv_scale2 hbIv) hfpB) hdNext
                cases hiBDiv : ivDivPos (ivSq nB) mNext with
                | none => simp only [hiBDiv] at hstep; cases hstep
                | some iBDiv =>
                    simp only [hiBDiv] at hstep
                    have hmNext_pos := ivDivPos_pos hiBDiv
                    have hm0b_pos : 0 < sukosdM0 b := sukosdM0_pos_of_gt hb_gt
                    have hiB : MemIv (sukosdFisherIntegrand1D b) (ivMulC cLam iBDiv) := by
                      rw [sukosdFisherIntegrand1D_def]
                      simp only [hm0b_pos, ↓reduceIte]
                      simpa [cLam_eq, ← mul_div_assoc] using
                        memIv_mulC cLam_nn (memIv_divPos (memIv_sq hnB) hmNext hiBDiv).2
                    have hiB_lo : 0 ≤ (ivMulC cLam iBDiv).lo := by
                      refine ivMulC_nonneg_lo cLam_nn (ivDivPos_nonneg_lo ?_ hiBDiv)
                      rw [ivSq_def]
                      split_ifs
                      · rw [floorDiv_def]
                        exact Int.ediv_nonneg (mul_self_nonneg _) ivScale_int_pos.le
                      · rw [floorDiv_def]
                        exact Int.ediv_nonneg (mul_self_nonneg _) ivScale_int_pos.le
                      · exact le_rfl
                    set m0Coarse := ivUnion st.m0
                      (ivAdd (ivMulNN sc.e st.m0) (ivMulNN sc.k0 fpBox))
                    set m0pCoarse := ivSub fpBox (ivMulC cLam m0Coarse)
                    set m0Hull := ivUnion
                      (ivAdd st.m0 (ivMul sc.hHalf m0pCoarse))
                      (ivSub mNext (ivMul sc.hHalf m0pCoarse))
                    cases hm0Ab : ivInter m0Coarse m0Hull with
                    | none => simp only [hm0Ab] at hstep; cases hstep
                    | some m0Ab =>
                        simp only [hm0Ab] at hstep
                        set tBox : Iv := ⟨st.aIv.lo, bIv.hi⟩
                        set vfpBox := ivMul ⟨2 * tBox.lo, 2 * tBox.hi⟩ dfpBox
                        set gBox := ivAdd vfpBox (ivMulC (2 * cLam) m0Ab)
                        set nCoarse := ivUnion st.nA
                          (ivAdd (ivMul sc.e st.nA) (ivMul sc.k0 gBox))
                        set npCoarse := ivSub gBox (ivMulC cLam nCoarse)
                        set nHull := ivUnion
                          (ivAdd st.nA (ivMul sc.hHalf npCoarse))
                          (ivSub nB (ivMul sc.hHalf npCoarse))
                        cases hnAb : ivInter nCoarse nHull with
                        | none => simp only [hnAb] at hstep; cases hstep
                        | some nAb =>
                            simp only [hnAb] at hstep
                            cases hrBox : ivDivPos nAb m0Ab with
                            | none => simp only [hrBox] at hstep; cases hstep
                            | some rBox =>
                                simp only [hrBox] at hstep
                                cases hsqDiv : ivDivPos (ivSq nAb) m0Ab with
                                | none => simp only [hsqDiv] at hstep; cases hstep
                                | some sqDiv =>
                                    simp only [hsqDiv, Option.some.injEq] at hstep
                                    subst hstep
                                    have hinc := step2_tot_increment_le ha_gt hab hb_eq hsc haIv
                                      hbIv hm0_lo hm0 hnA hiA hmNext hnB hiB hbox.1
                                      (fun v hv ↦ (hbox.2 v hv).1) (fun v hv ↦ (hbox.2 v hv).2.1)
                                      hm0Ab hnAb hrBox hsqDiv
                                    have htot' :
                                        let m0pBox := ivSub fpBox (ivMulC cLam m0Ab)
                                        let npBox := ivSub gBox (ivMulC cLam nAb)
                                        let ipBox := ivMulC cLam (ivMul rBox
                                          (ivSub ⟨2 * npBox.lo, 2 * npBox.hi⟩ (ivMul rBox m0pBox)))
                                        let trapHi :=
                                          ceilDiv (sc.hIv.hi * (st.iA.hi + (ivMulC cLam iBDiv).hi))
                                            (2 * ivScale) +
                                          ceilDiv ((ivSq sc.hIv).hi * (ipBox.hi - ipBox.lo))
                                            (8 * ivScale)
                                        let box0Hi :=
                                          ceilDiv (sc.hIv.hi * (ivMulC cLam sqDiv).hi) ivScale
                                        ∫ t in Set.Ioc (-19 / 1000 : ℝ) b,
                                          sukosdFisherIntegrand1D t ≤
                                          ((st.totHi + minInt trapHi box0Hi : ℤ) : ℝ) /
                                            ivScale := by
                                      dsimp only at hinc ⊢
                                      have hunion : Set.Ioc (-19 / 1000 : ℝ) b =
                                          Set.Ioc (-19 / 1000 : ℝ) a ∪ Set.Ioc a b :=
                                        (Set.Ioc_union_Ioc_eq_Ioc ham19 hab.le).symm
                                      have hdisj : Disjoint (Set.Ioc (-19 / 1000 : ℝ) a)
                                          (Set.Ioc a b) := by
                                        rw [Set.disjoint_iff]
                                        intro t ht
                                        linarith [ht.1.2, ht.2.1]
                                      have hint1 := integrableOn_sukosdFisherIntegrand1D_Ioc
                                        sukosdLeftEndpoint_lt_m19 ham19
                                      have hint2 := integrableOn_sukosdFisherIntegrand1D_Ioc
                                        ha_gt hab.le
                                      rw [hunion, setIntegral_union hdisj measurableSet_Ioc
                                        hint1 hint2]
                                      push_cast
                                      rw [add_div]
                                      linarith
                                    exact ⟨haDen, hm19_b, hbIv, hzB_lo, hzB, huB_lo0, huB,
                                      heuB_lo, heuB, hfpB_lo, hfpB, hdfpB, hmNext_pos.1.le,
                                      hmNext, hdNext, hnB, hiB_lo, hiB, htot'⟩

/-- Multi-step preservation of `StateValid` under `iterBlock (step2 sc) n`. -/
theorem iterBlock_valid {sc : StepConsts} (hsc : StepConstsValid sc) :
    ∀ (n : ℕ) {st st' : MeshState},
      st.aDen = sc.hDen → StateValid st → iterBlock (step2 sc) n st = some st' → StateValid st'
  | 0, st, st', _, hst, hiter => by
      rw [iterBlock_zero, Option.some.injEq] at hiter
      rwa [← hiter]
  | n + 1, st, st', hden, hst, hiter => by
      rw [iterBlock_succ] at hiter
      cases hs : step2 sc st with
      | none => simp only [hs] at hiter; cases hiter
      | some st1 =>
          simp only [hs] at hiter
          have hden1 : st1.aDen = st.aDen := by
            rw [step2_def] at hs
            cases hpt : ivFpPt (st.aNum + sc.hNum) st.aDen with
            | none => simp only [hpt] at hs; cases hs
            | some pt =>
                rcases pt with ⟨zB, uB, euB, fpB, dfpB⟩
                simp only [hpt] at hs
                split_ifs at hs
                split at hs
                · cases hs
                · split at hs
                  · cases hs
                  · split at hs
                    · cases hs
                    · split at hs
                      · cases hs
                      · split at hs
                        · cases hs
                        · split at hs
                          · cases hs; rfl
                          · cases hs
          exact iterBlock_valid hsc n (hden1.trans hden) (step2_valid hden hsc hst hs) hiter

/-- Preservation of `StateValid` under `runSeg hNum hDen n`. -/
theorem runSeg_valid {hNum hDen : ℤ} {n : ℕ} {st st' : MeshState}
    (hst : StateValid st) (hrun : runSeg hNum hDen n st = some st') : StateValid st' := by
  rw [runSeg_def] at hrun
  dsimp only at hrun
  cases hsc : makeStepConsts hNum hDen with
  | none => simp only [hsc] at hrun; cases hrun
  | some sc =>
      simp only [hsc] at hrun
      have hsc_valid := sound_makeStepConsts hsc
      have hsc_den : sc.hDen = hDen := by
        rw [makeStepConsts_def] at hsc
        split_ifs at hsc
        split at hsc
        · cases hsc
        · dsimp only at hsc
          split at hsc
          · cases hsc
          · split at hsc
            · cases hsc
            · split at hsc
              · cases hsc
              · split at hsc
                · cases hsc
                · cases hsc; rfl
      split_ifs at hrun with hpos hden_eq hrem
      · rw [iterStrict_eq_iter forceMeshState forceMeshState_eq_true] at hrun
        have ha_den : st.aDen = sc.hDen := by
          rw [beq_iff_eq] at hden_eq
          exact hden_eq.trans hsc_den.symm
        exact iterBlock_valid hsc_valid n ha_den hst hrun
      · rw [iterStrict_eq_iter forceMeshState forceMeshState_eq_true] at hrun
        have hdvd : st.aDen ∣ st.aNum * hDen :=
          Int.dvd_of_emod_eq_zero (beq_iff_eq.mp hrem)
        have haDen_pos : 0 < st.aDen := hst.1
        have hhDen_pos : 0 < hDen := hsc_den ▸ hsc_valid.2.1
        have ha_eq : (((st.aNum * hDen) / st.aDen : ℤ) : ℝ) / (hDen : ℝ) =
            (st.aNum : ℝ) / st.aDen := by
          have hmul_z : ((st.aNum * hDen) / st.aDen : ℤ) * st.aDen = st.aNum * hDen :=
            Int.ediv_mul_cancel hdvd
          have hmul_r : (((st.aNum * hDen) / st.aDen : ℤ) : ℝ) * (st.aDen : ℝ) =
              (st.aNum : ℝ) * (hDen : ℝ) := by exact_mod_cast hmul_z
          have ha_ne : (st.aDen : ℝ) ≠ 0 := by exact_mod_cast haDen_pos.ne'
          have hh_ne : (hDen : ℝ) ≠ 0 := by exact_mod_cast hhDen_pos.ne'
          rw [div_eq_div_iff hh_ne ha_ne]
          exact hmul_r
        set st0 : MeshState :=
          { st with aNum := (st.aNum * hDen) / st.aDen, aDen := hDen }
        have hst0_valid : StateValid st0 := by
          rcases hst with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
            h16, h17, h18⟩
          refine ⟨hhDen_pos, ?_, ?_, h3, ?_, h5, ?_, h7, ?_, h9, ?_, ?_, h12, ?_, ?_, ?_,
            h16, ?_, ?_⟩ <;> dsimp only [st0] at * <;> rwa [ha_eq]
        exact iterBlock_valid hsc_valid n hsc_den.symm hst0_valid hrun

/-- Soundness of the initial state constructor `initAtM19`. -/
theorem initAtM19_valid {st : MeshState} (hinit : initAtM19 = some st) : StateValid st := by
  rw [initAtM19_def] at hinit
  cases h20 : ivFpPt (-20) 1000 with
  | none => simp only [h20] at hinit; cases hinit
  | some p20 =>
      rcases p20 with ⟨z20, u20, eu20, fpM20, dfp20⟩
      cases he : ivExpPt (-146797) 100000000 with
      | none => simp only [h20, he] at hinit; cases hinit
      | some eInit =>
          cases h19 : ivFpPt (-19) 1000 with
          | none => simp only [h20, he, h19] at hinit; cases hinit
          | some p19 =>
              rcases p19 with ⟨zA, uA, euA, fpA, dfpA⟩
              simp only [h20, he, h19] at hinit
              let aIv := ivFromRat (-19) 1000
              let m0Box : Iv :=
                ⟨(ivMulNN (ivFromRat 1 1000) (ivMulNN eInit fpM20)).lo,
                  (ivMulNN (ivSub aIv ivV0) fpA).hi⟩
              let dCoeff : Iv := ⟨(ivFromRat (-201) 100).lo, (ivFromRat (-190) 100).hi⟩
              let nA := ivAdd (ivMul ⟨2 * aIv.lo, 2 * aIv.hi⟩ fpA) (ivMul dCoeff m0Box)
              cases hiADiv : ivDivPos (ivSq nA) m0Box with
              | none =>
                  have hi0 := hiADiv
                  dsimp only [nA, m0Box, dCoeff, aIv] at hi0
                  simp only [hi0] at hinit
                  cases hinit
              | some iADiv =>
                  have hi0 := hiADiv
                  dsimp only [nA, m0Box, dCoeff, aIv] at hi0
                  simp only [hi0, Option.some.injEq] at hinit
                  subst hinit
                  have ha_eq : ((-19 : ℤ) : ℝ) / (1000 : ℤ) = (-19 / 1000 : ℝ) := by norm_num
                  have ha_gt : sukosdLeftEndpoint < -19 / 1000 := sukosdLeftEndpoint_lt_m19
                  have hm20_gt : sukosdLeftEndpoint < -20 / 1000 := by
                    have := sukosdLeftEndpoint_mem_Ioo.2; linarith
                  obtain ⟨_, _, _, _, _, _, _, hfpM20_lo, hfpM20, _⟩ :=
                    memIv_ivFpPt (by decide : (0 : ℤ) < 1000) h20
                  have hfpM20' : MemIv (pairedShapePDF (-20 / 1000 : ℝ)) fpM20 := by
                    simpa [show ((-20 : ℤ) : ℝ) / (1000 : ℤ) = (-20 / 1000 : ℝ) by norm_num]
                      using hfpM20
                  obtain ⟨_, hzA_lo, hzA, huA_lo, huA, heuA_lo, heuA, hfpA_lo, hfpA, hdfpA⟩ :=
                    memIv_ivFpPt (by decide : (0 : ℤ) < 1000) h19
                  have heInit_lo := ivExpPt_nonneg_lo he
                  have heInit_mem : MemIv (Real.exp (-(sukosdLambda * (1 / 1000)))) eInit := by
                    have h1 := (memIv_ivExpPt he).2
                    have harg : ((-146797 : ℤ) : ℝ) / (100000000 : ℤ) =
                        -(sukosdLambda * (1 / 1000)) := by
                      rw [sukosdLambda_def]; norm_num
                    rwa [harg] at h1
                  have hfp_mono : MonotoneOn pairedShapePDF
                      (Set.Ioc sukosdLeftEndpoint (-19 / 1000)) := by
                    refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
                      (continuousOn_pairedShapePDF_Ioi.mono fun v hv ↦ hv.1)
                      (fun v hv ↦ by
                        rw [interior_Ioc] at hv
                        rw [pairedShapePDF_def]
                        exact (hasDerivAt_gevShapePDF_of_gt_leftEndpoint sukosdXi_posM
                          sukosdSigma_posM
                          (by rw [← sukosdLeftEndpoint_def]; exact hv.1)).differentiableAt
                          |>.differentiableWithinAt)
                      fun v hv ↦ ?_
                    rw [interior_Ioc] at hv
                    have hd_eq : deriv pairedShapePDF v =
                        gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v := by
                      rw [pairedShapePDF_def]
                      exact (hasDerivAt_gevShapePDF_of_gt_leftEndpoint sukosdXi_posM
                        sukosdSigma_posM (by rw [← sukosdLeftEndpoint_def]; exact hv.1)).deriv
                    rw [hd_eq, gevShapePDFDeriv_def]
                    have hz_eq : 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma) =
                        (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) := by
                      rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]
                      field_simp [sukosdXi_posM.ne', sukosdSigma_posM.ne']; ring
                    have hz_pos : 0 < 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma) := by
                      rw [hz_eq]
                      exact mul_pos (div_pos sukosdXi_posM sukosdSigma_posM) (sub_pos.mpr hv.1)
                    simp only [hz_pos, ↓reduceIte]
                    have hv0_lo : -251 / 10000 ≤ sukosdLeftEndpoint := by
                      have := abs_gevLeftEndpoint_sukosd_sub
                      rw [abs_sub_lt_iff, ← sukosdLeftEndpoint_def] at this
                      linarith [this.1, this.2]
                    have hz_lt : 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma) ≤ 1 / 10 := by
                      rw [hz_eq]
                      have hξσ : sukosdXi / sukosdSigma ≤ 16 := by
                        norm_num [sukosdXi_def, sukosdSigma_def]
                      nlinarith [hv.1, hv.2]
                    have hu_ge : sukosdXi + 1 ≤
                        (1 + sukosdXi * ((v - sukosdMu) / sukosdSigma)) ^ (-1 / sukosdXi) := by
                      have hz_inv : 10 ≤ (1 + sukosdXi * ((v - sukosdMu) / sukosdSigma))⁻¹ := by
                        rw [le_inv_comm₀ (by norm_num) hz_pos]; linarith
                      have h1_le : 1 ≤ 1 / sukosdXi := by norm_num [sukosdXi_def]
                      have hpow : 10 ≤
                          (1 + sukosdXi * ((v - sukosdMu) / sukosdSigma)) ^ (-1 / sukosdXi) := by
                        calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
                          _ ≤ (10 : ℝ) ^ (1 / sukosdXi) :=
                              Real.rpow_le_rpow_of_exponent_le (by norm_num) h1_le
                          _ ≤ ((1 + sukosdXi * ((v - sukosdMu) / sukosdSigma))⁻¹) ^
                              (1 / sukosdXi) :=
                              Real.rpow_le_rpow (by norm_num) hz_inv (by positivity [sukosdXi_posM])
                          _ = (1 + sukosdXi * ((v - sukosdMu) / sukosdSigma)) ^
                              (-1 / sukosdXi) := by
                              rw [Real.inv_rpow hz_pos.le, show (-1 / sukosdXi : ℝ) =
                                -(1 / sukosdXi) by ring, Real.rpow_neg hz_pos.le]
                      have hxi : sukosdXi + 1 ≤ 10 := by norm_num [sukosdXi_def]
                      linarith
                    exact mul_nonneg (gevShapePDF_nonneg sukosdSigma_posM v)
                      (div_nonneg (sub_nonneg.mpr hu_ge) (mul_pos sukosdSigma_posM hz_pos).le)
                  have haIv : MemIv (-19 / 1000 : ℝ) aIv := by
                    simpa [ha_eq] using memIv_ivFromRat (den := 1000) (by decide) (num := -19)
                  have hm0_lo_bound :
                      (((ivMulNN (ivFromRat 1 1000)
                        (ivMulNN eInit fpM20)).lo : ℤ) : ℝ) / ivScale ≤
                        sukosdM0 (-19 / 1000) := by
                    have h1 := memIv_mulNN (by decide) (ivMulNN_nonneg_lo heInit_lo hfpM20_lo)
                      (memIv_ivFromRat (den := 1000) (by decide) (num := 1))
                      (memIv_mulNN heInit_lo hfpM20_lo heInit_mem hfpM20')
                    have hle := h1.1
                    have hsub : Set.Ioc (-20 / 1000 : ℝ) (-19 / 1000) ⊆
                        Set.Ioc sukosdLeftEndpoint (-19 / 1000) :=
                      Set.Ioc_subset_Ioc hm20_gt.le le_rfl
                    have hconst := setIntegral_const (μ := volume)
                      (c := Real.exp (-(sukosdLambda * (1 / 1000))) *
                        pairedShapePDF (-20 / 1000))
                      (s := Set.Ioc (-20 / 1000 : ℝ) (-19 / 1000))
                    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num),
                      smul_eq_mul, show (-19 / 1000 : ℝ) - (-20 / 1000) = 1 / 1000 by norm_num]
                      at hconst
                    have hpt_le : ∀ v ∈ Set.Ioc (-20 / 1000 : ℝ) (-19 / 1000),
                        Real.exp (-(sukosdLambda * (1 / 1000))) * pairedShapePDF (-20 / 1000) ≤
                          Real.exp (-(sukosdLambda * (-19 / 1000 - v))) * pairedShapePDF v :=
                      fun v hv ↦ by
                        have hexp : Real.exp (-(sukosdLambda * (1 / 1000))) ≤
                            Real.exp (-(sukosdLambda * (-19 / 1000 - v))) :=
                          Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_posM, hv.1])
                        have hfp : pairedShapePDF (-20 / 1000) ≤ pairedShapePDF v :=
                          hfp_mono ⟨hm20_gt, by norm_num⟩ ⟨lt_trans hm20_gt hv.1, hv.2⟩ hv.1.le
                        exact mul_le_mul hexp hfp (gevShapePDF_nonneg sukosdSigma_posM _)
                          (Real.exp_pos _).le
                    have hint_sub := (integrableOn_exp_mul_pairedShapePDF' (-19 / 1000)).mono_set
                      hsub
                    have hmono_int := setIntegral_mono_on
                      (integrableOn_const (C := Real.exp (-(sukosdLambda * (1 / 1000))) *
                        pairedShapePDF (-20 / 1000))
                        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
                      hint_sub measurableSet_Ioc hpt_le
                    have hset_le : (∫ v in Set.Ioc (-20 / 1000 : ℝ) (-19 / 1000),
                        Real.exp (-(sukosdLambda * (-19 / 1000 - v))) * pairedShapePDF v) ≤
                        sukosdM0 (-19 / 1000) :=
                      setIntegral_mono_set (integrableOn_exp_mul_pairedShapePDF' (-19 / 1000))
                        (ae_of_all _ fun v ↦ mul_nonneg (Real.exp_pos _).le
                          (gevShapePDF_nonneg sukosdSigma_posM _))
                        (Eventually.of_forall hsub)
                    rw [hconst] at hmono_int
                    norm_num at hle
                    linarith
                  have hm0_hi_bound : sukosdM0 (-19 / 1000) ≤
                      (((ivMulNN (ivSub aIv ivV0) fpA).hi : ℤ) : ℝ) / ivScale := by
                    have hsub_lo : 0 ≤ (ivSub aIv ivV0).lo := by decide
                    have hfp19 : MemIv (pairedShapePDF (-19 / 1000 : ℝ)) fpA := by
                      simpa [ha_eq] using hfpA
                    have hmul := memIv_mulNN hsub_lo hfpA_lo (memIv_sub haIv memIv_ivV0) hfp19
                    have hpt_le : ∀ v ∈ Set.Ioc sukosdLeftEndpoint (-19 / 1000 : ℝ),
                        Real.exp (-(sukosdLambda * (-19 / 1000 - v))) * pairedShapePDF v ≤
                          pairedShapePDF (-19 / 1000) := fun v hv ↦ by
                      have hexp : Real.exp (-(sukosdLambda * (-19 / 1000 - v))) ≤ 1 :=
                        Real.exp_le_one_iff.mpr
                          (neg_nonpos.mpr (mul_nonneg sukosdLambda_posM.le (sub_nonneg.mpr hv.2)))
                      have hfp : pairedShapePDF v ≤ pairedShapePDF (-19 / 1000) :=
                        hfp_mono hv ⟨ha_gt, le_rfl⟩ hv.2
                      have hfp0 : 0 ≤ pairedShapePDF v := gevShapePDF_nonneg sukosdSigma_posM v
                      nlinarith [(Real.exp_pos (-(sukosdLambda * (-19 / 1000 - v)))).le, hfp0]
                    have hconst := setIntegral_const (μ := volume)
                      (c := pairedShapePDF (-19 / 1000))
                      (s := Set.Ioc sukosdLeftEndpoint (-19 / 1000 : ℝ))
                    rw [Measure.real, Real.volume_Ioc,
                      ENNReal.toReal_ofReal (sub_nonneg.mpr ha_gt.le), smul_eq_mul] at hconst
                    have hmono := setIntegral_mono_on
                      (integrableOn_exp_mul_pairedShapePDF' (-19 / 1000))
                      (integrableOn_const (C := pairedShapePDF (-19 / 1000))
                        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
                      measurableSet_Ioc hpt_le
                    rw [hconst] at hmono
                    exact (hmono.trans_eq rfl).trans hmul.2
                  have hm0_mem : MemIv (sukosdM0 (-19 / 1000)) m0Box :=
                    ⟨hm0_lo_bound, hm0_hi_bound⟩
                  have hm0_pos : 0 < sukosdM0 (-19 / 1000) := sukosdM0_pos_of_gt ha_gt
                  have hd_mem : MemIv (sukosdD (-19 / 1000)) (ivMul dCoeff m0Box) := by
                    have hD_lo : (-201 / 100 : ℝ) * sukosdM0 (-19 / 1000) ≤
                        sukosdD (-19 / 1000) := by
                      have h_int_d : IntegrableOn (fun v ↦
                          (4 * sukosdLambda * (-19 / 1000 - v) - 2 -
                            2 * sukosdLambda * (-19 / 1000)) *
                            Real.exp (-(sukosdLambda * (-19 / 1000 - v))) * pairedShapePDF v)
                          (Set.Ioc sukosdLeftEndpoint (-19 / 1000)) := by
                        refine ((integrableOn_exp_mul_pairedShapePDF' (-19 / 1000)).const_mul
                          (4 * sukosdLambda * 1 + 2 + 2 * sukosdLambda)).mono' ?_ ?_
                        · rw [pairedShapePDF_def]
                          exact (((by fun_prop : Measurable fun v : ℝ ↦
                            4 * sukosdLambda * (-19 / 1000 - v) - 2 -
                              2 * sukosdLambda * (-19 / 1000)).mul
                            (Real.measurable_exp.comp (by fun_prop))).mul
                            (measurable_gevShapePDF sukosdXi sukosdSigma
                              sukosdMu)).aestronglyMeasurable
                        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
                          have hv0_lo : -251 / 10000 ≤ sukosdLeftEndpoint := by
                            have := abs_gevLeftEndpoint_sukosd_sub
                            rw [abs_sub_lt_iff, ← sukosdLeftEndpoint_def] at this
                            linarith [this.1, this.2]
                          have htv : 0 ≤ -19 / 1000 - v ∧ -19 / 1000 - v ≤ 1 :=
                            ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩
                          have hlam : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
                          have hc_abs : |4 * sukosdLambda * (-19 / 1000 - v) - 2 -
                              2 * sukosdLambda * (-19 / 1000)| ≤
                              4 * sukosdLambda * 1 + 2 + 2 * sukosdLambda := by
                            rw [abs_le]; constructor <;> nlinarith [sukosdLambda_posM]
                          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
                            abs_of_nonneg (show 0 ≤ pairedShapePDF v from
                              gevShapePDF_nonneg sukosdSigma_posM v)]
                          have hfp : 0 ≤ pairedShapePDF v :=
                            gevShapePDF_nonneg sukosdSigma_posM v
                          have hexp_pos : 0 ≤ Real.exp (-(sukosdLambda * (-19 / 1000 - v))) :=
                            (Real.exp_pos _).le
                          calc |4 * sukosdLambda * (-19 / 1000 - v) - 2 -
                                2 * sukosdLambda * (-19 / 1000)| *
                                Real.exp (-(sukosdLambda * (-19 / 1000 - v))) * pairedShapePDF v
                              ≤ (4 * sukosdLambda * 1 + 2 + 2 * sukosdLambda) *
                                  Real.exp (-(sukosdLambda * (-19 / 1000 - v))) *
                                  pairedShapePDF v := by gcongr
                            _ = _ := by ring
                      rw [sukosdD_def, sukosdM0_def, ← integral_const_mul]
                      refine setIntegral_mono_on
                        ((integrableOn_exp_mul_pairedShapePDF' (-19 / 1000)).const_mul _)
                        h_int_d measurableSet_Ioc fun v hv ↦ ?_
                      have hbase : 0 ≤ Real.exp (-(sukosdLambda * (-19 / 1000 - v))) *
                          pairedShapePDF v :=
                        mul_nonneg (Real.exp_pos _).le
                          (show 0 ≤ pairedShapePDF v from gevShapePDF_nonneg sukosdSigma_posM v)
                      have hlam : sukosdLambda = 146797 / 100000 := sukosdLambda_def
                      have hc_lo : (-201 / 100 : ℝ) ≤ 4 * sukosdLambda * (-19 / 1000 - v) - 2 -
                          2 * sukosdLambda * (-19 / 1000) := by
                        have htv : 0 ≤ -19 / 1000 - v := sub_nonneg.mpr hv.2
                        nlinarith [sukosdLambda_posM]
                      nlinarith
                    have hD_hi : sukosdD (-19 / 1000) ≤
                        (-190 / 100 : ℝ) * sukosdM0 (-19 / 1000) := by
                      have h_int_d : IntegrableOn (fun v ↦
                          (4 * sukosdLambda * (-19 / 1000 - v) - 2 -
                            2 * sukosdLambda * (-19 / 1000)) *
                            Real.exp (-(sukosdLambda * (-19 / 1000 - v))) * pairedShapePDF v)
                          (Set.Ioc sukosdLeftEndpoint (-19 / 1000)) := by
                        refine ((integrableOn_exp_mul_pairedShapePDF' (-19 / 1000)).const_mul
                          (4 * sukosdLambda * 1 + 2 + 2 * sukosdLambda)).mono' ?_ ?_
                        · rw [pairedShapePDF_def]
                          exact (((by fun_prop : Measurable fun v : ℝ ↦
                            4 * sukosdLambda * (-19 / 1000 - v) - 2 -
                              2 * sukosdLambda * (-19 / 1000)).mul
                            (Real.measurable_exp.comp (by fun_prop))).mul
                            (measurable_gevShapePDF sukosdXi sukosdSigma
                              sukosdMu)).aestronglyMeasurable
                        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
                          have hv0_lo : -251 / 10000 ≤ sukosdLeftEndpoint := by
                            have := abs_gevLeftEndpoint_sukosd_sub
                            rw [abs_sub_lt_iff, ← sukosdLeftEndpoint_def] at this
                            linarith [this.1, this.2]
                          have htv : 0 ≤ -19 / 1000 - v ∧ -19 / 1000 - v ≤ 1 :=
                            ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩
                          have hc_abs : |4 * sukosdLambda * (-19 / 1000 - v) - 2 -
                              2 * sukosdLambda * (-19 / 1000)| ≤
                              4 * sukosdLambda * 1 + 2 + 2 * sukosdLambda := by
                            rw [abs_le]; constructor <;> nlinarith [sukosdLambda_posM]
                          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
                            abs_of_nonneg (show 0 ≤ pairedShapePDF v from
                              gevShapePDF_nonneg sukosdSigma_posM v)]
                          have hfp : 0 ≤ pairedShapePDF v :=
                            gevShapePDF_nonneg sukosdSigma_posM v
                          have hexp_pos : 0 ≤ Real.exp (-(sukosdLambda * (-19 / 1000 - v))) :=
                            (Real.exp_pos _).le
                          calc |4 * sukosdLambda * (-19 / 1000 - v) - 2 -
                                2 * sukosdLambda * (-19 / 1000)| *
                                Real.exp (-(sukosdLambda * (-19 / 1000 - v))) * pairedShapePDF v
                              ≤ (4 * sukosdLambda * 1 + 2 + 2 * sukosdLambda) *
                                  Real.exp (-(sukosdLambda * (-19 / 1000 - v))) *
                                  pairedShapePDF v := by gcongr
                            _ = _ := by ring
                      rw [sukosdD_def, sukosdM0_def, ← integral_const_mul]
                      refine setIntegral_mono_on h_int_d
                        ((integrableOn_exp_mul_pairedShapePDF' (-19 / 1000)).const_mul _)
                        measurableSet_Ioc fun v hv ↦ ?_
                      have hbase : 0 ≤ Real.exp (-(sukosdLambda * (-19 / 1000 - v))) *
                          pairedShapePDF v :=
                        mul_nonneg (Real.exp_pos _).le
                          (show 0 ≤ pairedShapePDF v from gevShapePDF_nonneg sukosdSigma_posM v)
                      have hv0_lo : -251 / 10000 ≤ sukosdLeftEndpoint := by
                        have := abs_gevLeftEndpoint_sukosd_sub
                        rw [abs_sub_lt_iff, ← sukosdLeftEndpoint_def] at this
                        linarith [this.1, this.2]
                      have hlam : sukosdLambda = 146797 / 100000 := sukosdLambda_def
                      have hc_hi : 4 * sukosdLambda * (-19 / 1000 - v) - 2 -
                          2 * sukosdLambda * (-19 / 1000) ≤ (-190 / 100 : ℝ) := by
                        have htv : -19 / 1000 - v ≤ 61 / 10000 := by linarith [hv.1]
                        nlinarith [sukosdLambda_posM]
                      nlinarith
                    set c_r : ℝ := sukosdD (-19 / 1000) / sukosdM0 (-19 / 1000)
                    have hc_mem : MemIv c_r dCoeff := by
                      have h1 := memIv_ivFromRat (den := 100) (by decide) (num := -201)
                      have h2 := memIv_ivFromRat (den := 100) (by decide) (num := -190)
                      have hc_lo : (-201 / 100 : ℝ) ≤ c_r := (le_div_iff₀ hm0_pos).mpr hD_lo
                      have hc_hi : c_r ≤ (-190 / 100 : ℝ) := (div_le_iff₀ hm0_pos).mpr hD_hi
                      exact ⟨h1.1.trans (by norm_num at hc_lo ⊢; linarith),
                        (by norm_num at hc_hi ⊢; linarith :
                          c_r ≤ ((-190 : ℤ) : ℝ) / 100).trans h2.2⟩
                    simpa [c_r, div_mul_cancel₀ _ hm0_pos.ne'] using memIv_mul hc_mem hm0_mem
                  have hnA_mem : MemIv (sukosdN (-19 / 1000)) nA := by
                    rw [sukosdN_def]
                    refine memIv_add (memIv_mul (memIv_scale2 haIv) ?_) hd_mem
                    simpa [ha_eq] using hfpA
                  have hiA_mem : MemIv (sukosdFisherIntegrand1D (-19 / 1000))
                      (ivMulC cLam iADiv) := by
                    rw [sukosdFisherIntegrand1D_def]
                    simp only [hm0_pos, ↓reduceIte]
                    simpa [cLam_eq, ← mul_div_assoc] using
                      memIv_mulC cLam_nn (memIv_divPos (memIv_sq hnA_mem) hm0_mem hiADiv).2
                  have hiA_lo : 0 ≤ (ivMulC cLam iADiv).lo := by
                    refine ivMulC_nonneg_lo cLam_nn (ivDivPos_nonneg_lo ?_ hiADiv)
                    rw [ivSq_def]
                    split_ifs
                    · rw [floorDiv_def]
                      exact Int.ediv_nonneg (mul_self_nonneg _) ivScale_int_pos.le
                    · rw [floorDiv_def]
                      exact Int.ediv_nonneg (mul_self_nonneg _) ivScale_int_pos.le
                    · exact le_rfl
                  have hm0Box_lo : 0 ≤ m0Box.lo :=
                    ivMulNN_nonneg_lo (by decide) (ivMulNN_nonneg_lo heInit_lo hfpM20_lo)
                  refine ⟨by norm_num, by rw [ha_eq], ?_, hzA_lo, ?_, huA_lo, ?_, heuA_lo, ?_,
                    hfpA_lo, ?_, ?_, hm0Box_lo, ?_, ?_, ?_, hiA_lo, ?_, ?_⟩
                  · simpa [ha_eq] using haIv
                  · simpa [ha_eq] using hzA
                  · simpa [ha_eq] using huA
                  · simpa [ha_eq] using heuA
                  · simpa [ha_eq] using hfpA
                  · simpa [ha_eq] using hdfpA
                  · simpa [ha_eq] using hm0_mem
                  · simpa [ha_eq] using hd_mem
                  · simpa [ha_eq] using hnA_mem
                  · simpa [ha_eq] using hiA_mem
                  · rw [ha_eq, Set.Ioc_self, setIntegral_empty]
                    norm_num [zero_div]

/-- `stChunk0` satisfies `StateValid`. -/
theorem stChunk0_valid : StateValid stChunk0 :=
  initAtM19_valid initAtM19_eq

/-- `stChunk6` satisfies `StateValid` (via kernel-verified chunks 1–6). -/
theorem stChunk6_valid : StateValid stChunk6 := by
  have hc1 := runChunk1_eq
  rw [runChunk1_def] at hc1
  cases hs11 : runSeg 1 4000 76 stChunk0 with
  | none => simp only [hs11] at hc1; cases hc1
  | some s11 =>
      cases hs12 : runSeg 1 2000 80 s11 with
      | none => simp only [hs11, hs12] at hc1; cases hc1
      | some s12 =>
          cases hs13 : runSeg 1 1000 60 s12 with
          | none => simp only [hs11, hs12, hs13] at hc1; cases hc1
          | some s13 =>
              simp only [hs11, hs12, hs13] at hc1
              have hst1 : StateValid stChunk1 :=
                runSeg_valid (runSeg_valid (runSeg_valid (runSeg_valid stChunk0_valid hs11) hs12)
                  hs13) hc1
              have hc2 := runChunk2_eq
              rw [runChunk2_def] at hc2
              cases hs21 : runSeg 1 125 100 stChunk1 with
              | none => simp only [hs21] at hc2; cases hc2
              | some s21 =>
                  simp only [hs21] at hc2
                  have hst2 : StateValid stChunk2 := runSeg_valid (runSeg_valid hst1 hs21) hc2
                  have hc3 := runChunk3_eq
                  rw [runChunk3_def] at hc3
                  cases hs31 : runSeg 1 80 96 stChunk2 with
                  | none => simp only [hs31] at hc3; cases hc3
                  | some s31 =>
                      simp only [hs31] at hc3
                      have hst3 : StateValid stChunk3 :=
                        runSeg_valid (runSeg_valid hst2 hs31) hc3
                      have hc4 := runChunk4_eq
                      rw [runChunk4_def] at hc4
                      cases hs41 : runSeg 1 50 50 stChunk3 with
                      | none => simp only [hs41] at hc4; cases hc4
                      | some s41 =>
                          simp only [hs41] at hc4
                          have hst4 : StateValid stChunk4 :=
                            runSeg_valid (runSeg_valid hst3 hs41) hc4
                          have hc5 := runChunk5_eq
                          rw [runChunk5_def] at hc5
                          cases hs51 : runSeg 1 5 100 stChunk4 with
                          | none => simp only [hs51] at hc5; cases hc5
                          | some s51 =>
                              simp only [hs51] at hc5
                              have hst5 : StateValid stChunk5 :=
                                runSeg_valid (runSeg_valid hst4 hs51) hc5
                              have hc6 := runChunk6_eq
                              rw [runChunk6_def] at hc6
                              cases hs61 : runSeg 1 2 70 stChunk5 with
                              | none => simp only [hs61] at hc6; cases hc6
                              | some s61 =>
                                  simp only [hs61] at hc6
                                  exact runSeg_valid (runSeg_valid hst5 hs61) hc6

/-- Certified midpoint integral upper bound
$\int_{-19/1000}^{200} I_{1\mathrm{D}}(t)\,dt \le 214825769905950 / 10^{14}$. -/
theorem midInterval_fisherInfo_le :
    ∫ t in Set.Ioc (-19 / 1000 : ℝ) 200, sukosdFisherIntegrand1D t ≤
      214825769905950 / 10 ^ 14 := by
  have hv := stChunk6_valid
  rw [StateValid_def, stChunk6_def] at hv
  dsimp only at hv
  have h200 : ((200 : ℤ) : ℝ) / (1 : ℤ) = 200 := by norm_num
  have hscale : ((214825769905950 : ℤ) : ℝ) / (ivScale : ℝ) = 214825769905950 / 10 ^ 14 := by
    rw [ivScale_def]; norm_num
  have htot := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [h200, hscale] at htot
  exact htot

/-- Certified interval enclosure of `sukosdM0 200`. -/
theorem stChunk6_m0_mem : MemIv (sukosdM0 200) stChunk6.m0 := by
  have hv := stChunk6_valid
  rw [StateValid_def, stChunk6_def] at hv
  dsimp only at hv
  have h200 : ((200 : ℤ) : ℝ) / (1 : ℤ) = 200 := by norm_num
  have hm0 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [h200] at hm0
  simpa [stChunk6_def] using hm0

/-- Certified interval enclosure of `sukosdN 200`. -/
theorem stChunk6_nA_mem : MemIv (sukosdN 200) stChunk6.nA := by
  have hv := stChunk6_valid
  rw [StateValid_def, stChunk6_def] at hv
  dsimp only at hv
  have h200 : ((200 : ℤ) : ℝ) / (1 : ℤ) = 200 := by norm_num
  have hn := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [h200] at hn
  simpa [stChunk6_def] using hn

end MeshStepAndChunkSoundness

end Papers.arxiv_1801_03055
