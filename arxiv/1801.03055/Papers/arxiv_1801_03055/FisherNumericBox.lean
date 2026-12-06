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

public import Papers.arxiv_1801_03055.FisherRegularity
public import Papers.arxiv_1801_03055.FisherNumericExpLog

/-!
# Soundness of Sükösd GEV Pointwise and Box Derivative Enclosures

Defines `zVal` and the second derivative `gevShapePDFDeriv2` of `pairedShapePDF` on
`(sukosdLeftEndpoint, ∞)`, verifies the exact derivative relation `hasDerivAt_pairedShapePDFDeriv`,
and proves soundness of pointwise `ivFpPt` and box-enclosure `memIv_fp_dfp_ddfp_box`.
-/

public section

namespace Papers.arxiv_1801_03055

section SukosdPointAndBoxSoundness

/-- Auxiliary scaled affine coordinate $z(v) = 1 + \xi (v - \mu) / \sigma$. -/
@[expose] noncomputable def zVal (v : ℝ) : ℝ :=
  1 + sukosdXi * ((v - sukosdMu) / sukosdSigma)

/-- Unfolding equation for `zVal`. -/
theorem zVal_def (v : ℝ) :
    zVal v = 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma) := rfl

/-- Affine endpoint factorization $z(v) = (\xi / \sigma) (v - v_0)$. -/
lemma zVal_eq_mul_sub (v : ℝ) :
    zVal v = (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) := by
  rw [zVal, sukosdLeftEndpoint_def, gevLeftEndpoint_def]
  have hξ : sukosdXi ≠ 0 := by norm_num [sukosdXi_def]
  have hσ : sukosdSigma ≠ 0 := by norm_num [sukosdSigma_def]
  field_simp [hξ, hσ]; ring

/-- Exact rational equality for `zRat`. -/
lemma zRat_eq (vNum vDen : ℤ) (hv : vDen ≠ 0) :
    ((zRat vNum vDen).1 : ℝ) / (zRat vNum vDen).2 = zVal ((vNum : ℝ) / vDen) := by
  rw [zRat_def]
  dsimp only [zVal]
  rw [sukosdXi_def, sukosdSigma_def, sukosdMu_def]
  have hvd : (vDen : ℝ) ≠ 0 := by exact_mod_cast hv
  field_simp [hvd]
  norm_num; ring

/-- Enclosure of `1 / sukosdLambda`. -/
theorem memIv_ivInvLam : MemIv (1 / sukosdLambda) ivInvLam := by
  rw [MemIv_def, ivInvLam_def, ivScale_def, sukosdLambda_def]
  norm_num

/-- Enclosure of `1 / sukosdXi`. -/
theorem memIv_ivInvXi : MemIv (1 / sukosdXi) ivInvXi := by
  rw [MemIv_def, ivInvXi_def, ivScale_def, sukosdXi_def]
  norm_num

/-- Enclosure of `1 / sukosdSigma`. -/
theorem memIv_ivInvSig : MemIv (1 / sukosdSigma) ivInvSig := by
  rw [MemIv_def, ivInvSig_def, ivScale_def, sukosdSigma_def]
  norm_num

/-- Enclosure of `sukosdLeftEndpoint`. -/
theorem memIv_ivV0 : MemIv sukosdLeftEndpoint ivV0 := by
  rw [MemIv_def, ivV0_def, ivScale_def, sukosdLeftEndpoint_def, gevLeftEndpoint_def,
    sukosdXi_def, sukosdSigma_def, sukosdMu_def]
  norm_num

/-- Second derivative of `pairedShapePDF` on `(sukosdLeftEndpoint, ∞)`. -/
@[expose] noncomputable def gevShapePDFDeriv2 (v : ℝ) : ℝ :=
  if 0 < zVal v then
    let z := zVal v
    let u := z ^ (-1 / sukosdXi)
    pairedShapePDF v *
      (((u - ((3 * sukosdXi + 3) / 2)) ^ 2 +
        ((sukosdXi + 1) * (2 * sukosdXi + 1) - ((3 * sukosdXi + 3) / 2) ^ 2)) /
        (sukosdSigma * z) ^ 2)
  else 0

/-- Unfolding equation for `gevShapePDFDeriv2`. -/
theorem gevShapePDFDeriv2_def (v : ℝ) :
    gevShapePDFDeriv2 v =
      if 0 < zVal v then
        let z := zVal v
        let u := z ^ (-1 / sukosdXi)
        pairedShapePDF v *
          (((u - ((3 * sukosdXi + 3) / 2)) ^ 2 +
            ((sukosdXi + 1) * (2 * sukosdXi + 1) - ((3 * sukosdXi + 3) / 2) ^ 2)) /
            (sukosdSigma * z) ^ 2)
      else 0 := rfl

/-- Exact derivative of `gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu` on `(v0, ∞)`. -/
theorem hasDerivAt_pairedShapePDFDeriv {v : ℝ} (hv : sukosdLeftEndpoint < v) :
    HasDerivAt (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu) (gevShapePDFDeriv2 v) v := by
  have hξ : 0 < sukosdXi := by norm_num [sukosdXi_def]
  have hσ : 0 < sukosdSigma := by norm_num [sukosdSigma_def]
  have hz : 0 < zVal v := by
    rw [zVal_eq_mul_sub]
    exact mul_pos (div_pos hξ hσ) (sub_pos.mpr hv)
  have hz_d : HasDerivAt zVal (sukosdXi / sukosdSigma) v := by
    rw [show zVal = fun t ↦ 1 + sukosdXi * ((t - sukosdMu) / sukosdSigma) from rfl]
    exact (((((hasDerivAt_id v).sub_const sukosdMu).div_const sukosdSigma).const_mul
      sukosdXi).const_add 1).congr_deriv (by ring)
  have hu_d : HasDerivAt (fun t ↦ zVal t ^ (-1 / sukosdXi))
      (-(zVal v ^ (-1 / sukosdXi)) / (sukosdSigma * zVal v)) v := by
    refine (hz_d.rpow_const (p := -1 / sukosdXi) (Or.inl hz.ne')).congr_deriv ?_
    have hpow : zVal v ^ (-1 / sukosdXi - 1) = zVal v ^ (-1 / sukosdXi) / zVal v := by
      rw [Real.rpow_sub_one hz.ne']
    rw [hpow]
    field_simp [hξ.ne', hσ.ne', hz.ne']
  have hfp_d : HasDerivAt pairedShapePDF (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) v :=
    hasDerivAt_gevShapePDF_of_gt_leftEndpoint hξ hσ hv
  let r : ℝ → ℝ := fun t ↦ (zVal t ^ (-1 / sukosdXi) - (sukosdXi + 1)) / (sukosdSigma * zVal t)
  have hr_d : HasDerivAt r
      ((-(sukosdXi + 1) * zVal v ^ (-1 / sukosdXi) + sukosdXi * (sukosdXi + 1)) /
        (sukosdSigma * zVal v) ^ 2) v := by
    have hnum : HasDerivAt (fun t ↦ zVal t ^ (-1 / sukosdXi) - (sukosdXi + 1))
        (-(zVal v ^ (-1 / sukosdXi)) / (sukosdSigma * zVal v)) v := hu_d.sub_const _
    have hden : HasDerivAt (fun t ↦ sukosdSigma * zVal t) (sukosdSigma * (sukosdXi / sukosdSigma))
        v := hz_d.const_mul sukosdSigma
    refine (hnum.div hden (mul_pos hσ hz).ne').congr_deriv ?_
    field_simp [hσ.ne', hz.ne']
    ring
  refine ((hfp_d.mul hr_d).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hv) fun t ht ↦ ?_)).congr_deriv ?_
  · have hzt : 0 < zVal t := by
      rw [zVal_eq_mul_sub]; exact mul_pos (div_pos hξ hσ) (sub_pos.mpr ht)
    rw [gevShapePDFDeriv_def, ← pairedShapePDF_def]
    dsimp only [zVal, r] at hzt ⊢
    simp only [hzt, ↓reduceIte]; rfl
  · rw [gevShapePDFDeriv2_def, gevShapePDFDeriv_def, ← pairedShapePDF_def]
    have hsz : sukosdSigma * zVal v ≠ 0 := (mul_pos hσ hz).ne'
    dsimp only [zVal, r] at hz hsz ⊢
    simp only [hz, ↓reduceIte]
    field_simp [hsz]
    ring

/-- Pointwise soundness of `ivFpPt`. -/
theorem memIv_ivFpPt {vNum vDen : ℤ} {zIv uIv euIv fpIv dfpIv : Iv}
    (hvDen : 0 < vDen) (hpt : ivFpPt vNum vDen = some (zIv, uIv, euIv, fpIv, dfpIv)) :
    let v : ℝ := (vNum : ℝ) / vDen
    sukosdLeftEndpoint < v ∧
      0 < zIv.lo ∧ MemIv (zVal v) zIv ∧
      0 ≤ uIv.lo ∧ MemIv (zVal v ^ (-1 / sukosdXi)) uIv ∧
      0 ≤ euIv.lo ∧ MemIv (Real.exp (-(zVal v ^ (-1 / sukosdXi)))) euIv ∧
      0 ≤ fpIv.lo ∧ MemIv (pairedShapePDF v) fpIv ∧
      MemIv (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) dfpIv := by
  rw [ivFpPt_def] at hpt
  dsimp only at hpt
  split_ifs at hpt with hz_cond
  · simp only [Bool.and_eq_true, bltInt_iff] at hz_cond
    rcases hz_cond with ⟨hzNum, hzDen⟩
    cases hlz : ivLogRat (zRat vNum vDen).1 (zRat vNum vDen).2 with
    | none => simp [hlz] at hpt
    | some lz =>
        simp only [hlz] at hpt
        cases hu : ivExpFast (ivNeg (ivMul ivInvXi lz)) with
        | none => simp [hu] at hpt
        | some uI =>
            simp only [hu] at hpt
            cases heu : ivExpFast (ivNeg uI) with
            | none => simp [heu] at hpt
            | some euI =>
                simp only [heu] at hpt
                cases huz : ivDivPos uI (ivFromRat (zRat vNum vDen).1 (zRat vNum vDen).2) with
                | none => simp [huz] at hpt
                | some uz =>
                    simp only [huz] at hpt
                    cases hdfp : ivDivPos (ivSub uI ivXiP1)
                        (ivMulC cSig (ivFromRat (zRat vNum vDen).1 (zRat vNum vDen).2)) with
                    | none => simp [hdfp] at hpt
                    | some dfpDiv =>
                        simp only [hdfp, Option.some.injEq, Prod.mk.injEq] at hpt
                        rcases hpt with ⟨rfl, rfl, rfl, rfl, rfl⟩
                        have hξ : 0 < sukosdXi := by norm_num [sukosdXi_def]
                        have hσ : 0 < sukosdSigma := by norm_num [sukosdSigma_def]
                        set v : ℝ := (vNum : ℝ) / vDen
                        have hz_eq : zVal v = ((zRat vNum vDen).1 : ℝ) / (zRat vNum vDen).2 :=
                          (zRat_eq vNum vDen hvDen.ne').symm
                        have hz_pos : 0 < zVal v := by
                          rw [hz_eq]
                          exact div_pos (by exact_mod_cast hzNum) (by exact_mod_cast hzDen)
                        have hv_gt : sukosdLeftEndpoint < v := by
                          rw [zVal_eq_mul_sub] at hz_pos
                          have hsub : 0 < v - sukosdLeftEndpoint :=
                            (mul_pos_iff_of_pos_left (div_pos hξ hσ)).mp hz_pos
                          linarith
                        have hz_mem : MemIv (zVal v)
                            (ivFromRat (zRat vNum vDen).1 (zRat vNum vDen).2) := by
                          rw [hz_eq]; exact memIv_ivFromRat hzDen
                        have hz_lo : 0 <
                            (ivFromRat (zRat vNum vDen).1 (zRat vNum vDen).2).lo :=
                          (ivDivPos_pos huz).1
                        have hlz_mem : MemIv (Real.log (zVal v)) lz := by
                          rw [hz_eq]; exact (memIv_ivLogRat hlz).2.2
                        have hu_eq : zVal v ^ (-1 / sukosdXi) =
                            Real.exp (-((1 / sukosdXi) * Real.log (zVal v))) := by
                          rw [Real.rpow_def_of_pos hz_pos]
                          congr 1; ring
                        have hu_mem : MemIv (zVal v ^ (-1 / sukosdXi)) uI := by
                          rw [hu_eq]
                          exact memIv_ivExpFast
                            (memIv_neg (memIv_mul memIv_ivInvXi hlz_mem)) hu
                        have hu_lo := ivExpFast_nonneg_lo hu
                        have heu_mem : MemIv (Real.exp (-(zVal v ^ (-1 / sukosdXi)))) euI :=
                          memIv_ivExpFast (memIv_neg hu_mem) heu
                        have heu_lo := ivExpFast_nonneg_lo heu
                        have huz_mem : MemIv ((zVal v ^ (-1 / sukosdXi)) / zVal v) uz :=
                          (memIv_divPos hu_mem hz_mem huz).2
                        have huz_lo := ivDivPos_nonneg_lo hu_lo huz
                        have hinvSig_lo : 0 ≤ ivInvSig.lo := by rw [ivInvSig_def]; norm_num
                        have hpow_div : zVal v ^ (-1 - 1 / sukosdXi) =
                            zVal v ^ (-1 / sukosdXi) / zVal v := by
                          rw [show (-1 - 1 / sukosdXi : ℝ) = (-1 / sukosdXi) - 1 by ring,
                            Real.rpow_sub_one hz_pos.ne']
                        have hfp_eq : pairedShapePDF v =
                            (1 / sukosdSigma) * ((zVal v ^ (-1 / sukosdXi) / zVal v) *
                              Real.exp (-(zVal v ^ (-1 / sukosdXi)))) := by
                          rw [pairedShapePDF_def, gevShapePDF_def]
                          dsimp only [zVal] at hz_pos hpow_div ⊢
                          simp only [hz_pos, ↓reduceIte, hpow_div]; ring
                        have hfp_mem : MemIv (pairedShapePDF v)
                            (ivMulNN ivInvSig (ivMulNN uz euI)) := by
                          rw [hfp_eq]
                          exact memIv_mulNN hinvSig_lo (ivMulNN_nonneg_lo huz_lo heu_lo)
                            memIv_ivInvSig (memIv_mulNN huz_lo heu_lo huz_mem heu_mem)
                        have hfp_lo :=
                          ivMulNN_nonneg_lo hinvSig_lo (ivMulNN_nonneg_lo huz_lo heu_lo)
                        have hxiP1_mem : MemIv (sukosdXi + 1) ivXiP1 := by
                          rw [MemIv_def, ivXiP1_def, ivScale_def, sukosdXi_def]
                          norm_num
                        have hcSig_nn : 0 ≤ cSig := by rw [cSig_def]; norm_num
                        have hcSig_eq : (cSig : ℝ) / ivScale = sukosdSigma := by
                          rw [cSig_def, ivScale_def, sukosdSigma_def]
                          norm_num
                        have hsz_mem : MemIv (sukosdSigma * zVal v)
                            (ivMulC cSig (ivFromRat (zRat vNum vDen).1 (zRat vNum vDen).2)) := by
                          simpa [hcSig_eq] using memIv_mulC hcSig_nn hz_mem
                        have hdfpDiv_mem :=
                          (memIv_divPos (memIv_sub hu_mem hxiP1_mem) hsz_mem hdfp).2
                        have hdfp_eq : gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v =
                            pairedShapePDF v *
                              ((zVal v ^ (-1 / sukosdXi) - (sukosdXi + 1)) /
                                (sukosdSigma * zVal v)) := by
                          rw [gevShapePDFDeriv_def, pairedShapePDF_def]
                          dsimp only [zVal] at hz_pos ⊢
                          simp only [hz_pos, ↓reduceIte]
                        have hdfp_mem : MemIv (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v)
                            (ivMul (ivMulNN ivInvSig (ivMulNN uz euI)) dfpDiv) := by
                          rw [hdfp_eq]
                          exact memIv_mul hfp_mem hdfpDiv_mem
                        exact ⟨hv_gt, hz_lo, hz_mem, hu_lo, hu_mem, heu_lo, heu_mem,
                          hfp_lo, hfp_mem, hdfp_mem⟩

/-- Uniform enclosure of `pairedShapePDF`, `gevShapePDFDeriv`, and `gevShapePDFDeriv2`
over a mesh interval `[a, b]`. -/
theorem memIv_fp_dfp_ddfp_box {a b : ℝ} (_hab : a ≤ b) (ha_gt : sukosdLeftEndpoint < a)
    {zA zB uA uB euA euB dfpDiv ddfpDiv : Iv}
    (hzA_pos : 0 < zA.lo) (hz_le : zA.lo ≤ zB.hi)
    (huB_pos : 0 < uB.lo) (_hu_le : uB.lo ≤ uA.hi)
    (heu_nn : 0 ≤ euA.lo) (_heu_le : euA.lo ≤ euB.hi)
    (hzA : MemIv (zVal a) zA) (hzB : MemIv (zVal b) zB)
    (huA : MemIv (zVal a ^ (-1 / sukosdXi)) uA) (huB : MemIv (zVal b ^ (-1 / sukosdXi)) uB)
    (heuA : MemIv (Real.exp (-(zVal a ^ (-1 / sukosdXi)))) euA)
    (heuB : MemIv (Real.exp (-(zVal b ^ (-1 / sukosdXi)))) euB)
    (hdfpDiv : ivDivPos (ivSub ⟨uB.lo, uA.hi⟩ ivXiP1) (ivMulC cSig ⟨zA.lo, zB.hi⟩) =
      some dfpDiv)
    (hddfpDiv : ivDivPos (ivAdd (ivSq (ivSub ⟨uB.lo, uA.hi⟩ ivUStar)) ivQMin)
      (ivSq (ivMulC cSig ⟨zA.lo, zB.hi⟩)) = some ddfpDiv) :
    let uzBox : Iv :=
      ⟨floorDiv (uB.lo * ivScale) zB.hi, ceilDiv (uA.hi * ivScale) zA.lo⟩
    let fpBox := ivMulNN ivInvSig (ivMulNN uzBox ⟨euA.lo, euB.hi⟩)
    let dfpBox := ivMul fpBox dfpDiv
    let ddfpBox := ivMul fpBox ddfpDiv
    0 ≤ fpBox.lo ∧
      ∀ v ∈ Set.Icc a b,
        MemIv (pairedShapePDF v) fpBox ∧
        MemIv (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) dfpBox ∧
        MemIv (gevShapePDFDeriv2 v) ddfpBox := by
  intro uzBox fpBox dfpBox ddfpBox
  have hξ : 0 < sukosdXi := by norm_num [sukosdXi_def]
  have hσ : 0 < sukosdSigma := by norm_num [sukosdSigma_def]
  have hzA_pos_r : 0 < zVal a := by
    rw [zVal_eq_mul_sub]; exact mul_pos (div_pos hξ hσ) (sub_pos.mpr ha_gt)
  have hzB_hi_pos : 0 < zB.hi := lt_of_lt_of_le hzA_pos hz_le
  have huz_lo_nn : 0 ≤ uzBox.lo := by
    dsimp only [uzBox]
    rw [floorDiv_def]
    exact Int.ediv_nonneg (mul_nonneg huB_pos.le ivScale_int_pos.le) hzB_hi_pos.le
  have hinvSig_lo : 0 ≤ ivInvSig.lo := by rw [ivInvSig_def]; norm_num
  have hfp_lo_nn : 0 ≤ fpBox.lo :=
    ivMulNN_nonneg_lo hinvSig_lo (ivMulNN_nonneg_lo huz_lo_nn heu_nn)
  refine ⟨hfp_lo_nn, fun v hv ↦ ?_⟩
  have hv_gt : sukosdLeftEndpoint < v := lt_of_lt_of_le ha_gt hv.1
  have hzv_pos : 0 < zVal v := by
    rw [zVal_eq_mul_sub]; exact mul_pos (div_pos hξ hσ) (sub_pos.mpr hv_gt)
  have hzv_ab : zVal a ≤ zVal v ∧ zVal v ≤ zVal b := by
    rw [zVal_eq_mul_sub a, zVal_eq_mul_sub v, zVal_eq_mul_sub b]
    have hξσ : 0 ≤ sukosdXi / sukosdSigma := div_nonneg hξ.le hσ.le
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [hv.1]) hξσ,
      mul_le_mul_of_nonneg_left (by linarith [hv.2]) hξσ⟩
  have hz_box : MemIv (zVal v) ⟨zA.lo, zB.hi⟩ :=
    ⟨hzA.1.trans hzv_ab.1, hzv_ab.2.trans hzB.2⟩
  have hu_ab : zVal b ^ (-1 / sukosdXi) ≤ zVal v ^ (-1 / sukosdXi) ∧
      zVal v ^ (-1 / sukosdXi) ≤ zVal a ^ (-1 / sukosdXi) := by
    have hneg : -1 / sukosdXi ≤ 0 := by rw [neg_div, neg_nonpos]; positivity [hξ]
    exact ⟨Real.rpow_le_rpow_of_nonpos hzv_pos hzv_ab.2 hneg,
      Real.rpow_le_rpow_of_nonpos hzA_pos_r hzv_ab.1 hneg⟩
  have hu_box : MemIv (zVal v ^ (-1 / sukosdXi)) ⟨uB.lo, uA.hi⟩ :=
    ⟨huB.1.trans hu_ab.1, hu_ab.2.trans huA.2⟩
  have heu_box : MemIv (Real.exp (-(zVal v ^ (-1 / sukosdXi)))) ⟨euA.lo, euB.hi⟩ :=
    ⟨heuA.1.trans (Real.exp_le_exp.mpr (by linarith [hu_ab.2])),
      (Real.exp_le_exp.mpr (by linarith [hu_ab.1])).trans heuB.2⟩
  have huz_box : MemIv (zVal v ^ (-1 / sukosdXi) / zVal v) uzBox := by
    have hu_nn : 0 ≤ (uB.lo : ℝ) / ivScale :=
      div_nonneg (by exact_mod_cast huB_pos.le) ivScale_pos.le
    have hz_lo_pos : 0 < (zA.lo : ℝ) / ivScale :=
      div_pos (by exact_mod_cast hzA_pos) ivScale_pos
    have hdiv_lo : (uB.lo : ℝ) / ivScale / ((zB.hi : ℝ) / ivScale) ≤
        zVal v ^ (-1 / sukosdXi) / zVal v :=
      div_le_div₀ (le_trans hu_nn hu_box.1) hu_box.1 hzv_pos hz_box.2
    have hdiv_hi : zVal v ^ (-1 / sukosdXi) / zVal v ≤
        (uA.hi : ℝ) / ivScale / ((zA.lo : ℝ) / ivScale) :=
      div_le_div₀ (hu_nn.trans (hu_box.1.trans hu_box.2)) hu_box.2 hz_lo_pos hz_box.1
    have hfl := div_le_div_of_nonneg_right (floorDiv_le_div (a := uB.lo * ivScale) hzB_hi_pos)
      ivScale_pos.le
    have hce := div_le_div_of_nonneg_right (div_le_ceilDiv (a := uA.hi * ivScale) hzA_pos)
      ivScale_pos.le
    have hfl_eq : ((uB.lo * ivScale : ℤ) : ℝ) / zB.hi / ivScale =
        (uB.lo : ℝ) / ivScale / ((zB.hi : ℝ) / ivScale) := by
      push_cast; field_simp [ivScale_pos.ne', show (zB.hi : ℝ) ≠ 0 by exact_mod_cast hzB_hi_pos.ne']
    have hce_eq : ((uA.hi * ivScale : ℤ) : ℝ) / zA.lo / ivScale =
        (uA.hi : ℝ) / ivScale / ((zA.lo : ℝ) / ivScale) := by
      push_cast; field_simp [ivScale_pos.ne', show (zA.lo : ℝ) ≠ 0 by exact_mod_cast hzA_pos.ne']
    rw [hfl_eq] at hfl; rw [hce_eq] at hce
    exact ⟨hfl.trans hdiv_lo, hdiv_hi.trans hce⟩
  have hpow_div : zVal v ^ (-1 - 1 / sukosdXi) = zVal v ^ (-1 / sukosdXi) / zVal v := by
    rw [show (-1 - 1 / sukosdXi : ℝ) = (-1 / sukosdXi) - 1 by ring, Real.rpow_sub_one hzv_pos.ne']
  have hfp_eq : pairedShapePDF v =
      (1 / sukosdSigma) * ((zVal v ^ (-1 / sukosdXi) / zVal v) *
        Real.exp (-(zVal v ^ (-1 / sukosdXi)))) := by
    rw [pairedShapePDF_def, gevShapePDF_def]
    dsimp only [zVal] at hzv_pos hpow_div ⊢
    simp only [hzv_pos, ↓reduceIte, hpow_div]; ring
  have hfp_mem : MemIv (pairedShapePDF v) fpBox := by
    rw [hfp_eq]
    exact memIv_mulNN hinvSig_lo (ivMulNN_nonneg_lo huz_lo_nn heu_nn) memIv_ivInvSig
      (memIv_mulNN huz_lo_nn heu_nn huz_box heu_box)
  have hcSig_nn : 0 ≤ cSig := by rw [cSig_def]; norm_num
  have hcSig_eq : (cSig : ℝ) / ivScale = sukosdSigma := by
    rw [cSig_def, ivScale_def, sukosdSigma_def]
    norm_num
  have hsz_box : MemIv (sukosdSigma * zVal v) (ivMulC cSig ⟨zA.lo, zB.hi⟩) := by
    simpa [hcSig_eq] using memIv_mulC hcSig_nn hz_box
  have hxiP1_mem : MemIv (sukosdXi + 1) ivXiP1 := by
    rw [MemIv_def, ivXiP1_def, ivScale_def, sukosdXi_def]
    norm_num
  have hdfpDiv_mem := (memIv_divPos (memIv_sub hu_box hxiP1_mem) hsz_box hdfpDiv).2
  have hdfp_eq : gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v =
      pairedShapePDF v *
        ((zVal v ^ (-1 / sukosdXi) - (sukosdXi + 1)) / (sukosdSigma * zVal v)) := by
    rw [gevShapePDFDeriv_def, pairedShapePDF_def]
    dsimp only [zVal] at hzv_pos ⊢
    simp only [hzv_pos, ↓reduceIte]
  have hdfp_mem : MemIv (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) dfpBox := by
    rw [hdfp_eq]; exact memIv_mul hfp_mem hdfpDiv_mem
  have huStar_mem : MemIv ((3 * sukosdXi + 3) / 2) ivUStar := by
    rw [MemIv_def, ivUStar_def, ivScale_def, sukosdXi_def]
    norm_num
  have hqMin_mem :
      MemIv ((sukosdXi + 1) * (2 * sukosdXi + 1) - ((3 * sukosdXi + 3) / 2) ^ 2) ivQMin := by
    rw [MemIv_def, ivQMin_def, ivScale_def, sukosdXi_def]
    norm_num
  have hq_mem := memIv_add (memIv_sq (memIv_sub hu_box huStar_mem)) hqMin_mem
  have hsz2_mem := memIv_sq hsz_box
  have hddfpDiv_mem := (memIv_divPos hq_mem hsz2_mem hddfpDiv).2
  have hddfp_eq : gevShapePDFDeriv2 v =
      pairedShapePDF v *
        (((zVal v ^ (-1 / sukosdXi) - (3 * sukosdXi + 3) / 2) ^ 2 +
          ((sukosdXi + 1) * (2 * sukosdXi + 1) - ((3 * sukosdXi + 3) / 2) ^ 2)) /
          (sukosdSigma * zVal v) ^ 2) := by
    dsimp [gevShapePDFDeriv2]
    simp only [hzv_pos, ↓reduceIte]
  have hddfp_mem : MemIv (gevShapePDFDeriv2 v) ddfpBox := by
    rw [hddfp_eq]; exact memIv_mul hfp_mem hddfpDiv_mem
  exact ⟨hfp_mem, hdfp_mem, hddfp_mem⟩

end SukosdPointAndBoxSoundness

end Papers.arxiv_1801_03055
