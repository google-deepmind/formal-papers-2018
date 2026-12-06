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

public import Papers.arxiv_1801_03055.FisherNumericBox
public import Papers.arxiv_1801_03055.FisherRightTail

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Soundness of Mesh Step Constants, Taylor Bounds, and Trapezoid Quadrature

Proves soundness of `makeStepConsts`, second-order Taylor remainder bounds via double MVT,
convex-combination ODE coarse bounds (`m0Coarse` / `nCoarse`), midpoint hull enclosures, and the
second-order trapezoid error bound $\frac{h^2}{8}(U - L)$ used by
`Papers.arxiv_1801_03055.FisherNumericStep`.
-/

public section

open Filter MeasureTheory

namespace Papers.arxiv_1801_03055

section StepConstantsAndAnalysisHelpers

private lemma sukosdLambda_posS : 0 < sukosdLambda := by norm_num [sukosdLambda_def]

private lemma div_min_eqS {a b c : ℝ} (hc : 0 ≤ c) : min a b / c = min (a / c) (b / c) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right (le_of_not_ge h),
      min_eq_right (div_le_div_of_nonneg_right (le_of_not_ge h) hc)]

private lemma div_max_eqS {a b c : ℝ} (hc : 0 ≤ c) : max a b / c = max (a / c) (b / c) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left (le_of_not_ge h),
      max_eq_left (div_le_div_of_nonneg_right (le_of_not_ge h) hc)]

/-- Exact $j$-th exponential-moment integral $K_j(h) = \int_0^h s^j e^{-\lambda(h - s)}\,ds$. -/
@[expose] noncomputable def stepK (j : ℕ) (h : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..h, s ^ j * Real.exp (-(sukosdLambda * (h - s)))

/-- Unfolding equation for `stepK`. -/
theorem stepK_def (j : ℕ) (h : ℝ) :
    stepK j h = ∫ s in (0 : ℝ)..h, s ^ j * Real.exp (-(sukosdLambda * (h - s))) := rfl

/-- Nonnegativity of `stepK j h` for `0 ≤ h`. -/
theorem stepK_nonneg (j : ℕ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ stepK j h := by
  rw [stepK_def]
  exact intervalIntegral.integral_nonneg hh fun s hs ↦
    mul_nonneg (pow_nonneg hs.1 j) (Real.exp_pos _).le

/-- Exact evaluation of `stepK 0 h`: $(1 - e^{-\lambda h}) / \lambda$. -/
theorem stepK_zero (h : ℝ) :
    stepK 0 h = (1 / sukosdLambda) * (1 - Real.exp (-(sukosdLambda * h))) := by
  let F : ℝ → ℝ := fun s ↦ (1 / sukosdLambda) * Real.exp (-(sukosdLambda * (h - s)))
  have hderiv : ∀ s ∈ Set.uIcc 0 h,
      HasDerivAt F ((s ^ 0) * Real.exp (-(sukosdLambda * (h - s)))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(sukosdLambda * (h - t))) sukosdLambda s := by
      simpa using (((hasDerivAt_id s).const_sub h).const_mul sukosdLambda).fun_neg.congr_deriv
        (by ring)
    refine (h1.exp.const_mul (1 / sukosdLambda)).congr_deriv ?_
    have hlam : sukosdLambda ≠ 0 := sukosdLambda_posS.ne'
    simp only [pow_zero, one_mul]
    field_simp [hlam]
  have hint : IntervalIntegrable
      (fun s ↦ s ^ 0 * Real.exp (-(sukosdLambda * (h - s)))) volume 0 h :=
    (by fun_prop : Continuous fun s : ℝ ↦
      s ^ 0 * Real.exp (-(sukosdLambda * (h - s)))).intervalIntegrable 0 h
  rw [stepK_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one, sub_zero]
  ring

/-- Strict positivity of `stepK 0 h` for `0 < h`. -/
theorem stepK_zero_pos {h : ℝ} (hh : 0 < h) : 0 < stepK 0 h := by
  rw [stepK_zero]
  have hexp : Real.exp (-(sukosdLambda * h)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos sukosdLambda_posS hh))
  exact mul_pos (one_div_pos.mpr sukosdLambda_posS) (sub_pos.mpr hexp)

/-- Monotonicity of `stepK 0` on `[0, ∞)`. -/
theorem stepK_zero_le_stepK_zero {a b : ℝ} (hab : a ≤ b) : stepK 0 a ≤ stepK 0 b := by
  rw [stepK_zero, stepK_zero]
  have hexp : Real.exp (-(sukosdLambda * b)) ≤ Real.exp (-(sukosdLambda * a)) :=
    Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_posS])
  have h1 : 0 ≤ (1 / sukosdLambda : ℝ) := (one_div_pos.mpr sukosdLambda_posS).le
  nlinarith

/-- Integration-by-parts recurrence for `stepK (j + 1) h`. -/
theorem stepK_succ (j : ℕ) (h : ℝ) :
    stepK (j + 1) h = (1 / sukosdLambda) * (h ^ (j + 1) - (j + 1 : ℝ) * stepK j h) := by
  let u : ℝ → ℝ := fun s ↦ s ^ (j + 1)
  let u' : ℝ → ℝ := fun s ↦ (j + 1 : ℝ) * s ^ j
  let v : ℝ → ℝ := fun s ↦ (1 / sukosdLambda) * Real.exp (-(sukosdLambda * (h - s)))
  let v' : ℝ → ℝ := fun s ↦ Real.exp (-(sukosdLambda * (h - s)))
  have hu : ∀ s ∈ Set.uIcc 0 h, HasDerivAt u (u' s) s := fun s _ ↦ by
    simpa [u, u'] using hasDerivAt_pow (j + 1) s
  have hv : ∀ s ∈ Set.uIcc 0 h, HasDerivAt v (v' s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(sukosdLambda * (h - t))) sukosdLambda s := by
      simpa using (((hasDerivAt_id s).const_sub h).const_mul sukosdLambda).fun_neg.congr_deriv
        (by ring)
    refine (h1.exp.const_mul (1 / sukosdLambda)).congr_deriv ?_
    have hlam : sukosdLambda ≠ 0 := sukosdLambda_posS.ne'
    dsimp only [v']
    field_simp [hlam]
  have hu' : IntervalIntegrable u' volume 0 h :=
    (by dsimp [u']; fun_prop : Continuous u').intervalIntegrable 0 h
  have hv' : IntervalIntegrable v' volume 0 h :=
    (by dsimp [v']; fun_prop : Continuous v').intervalIntegrable 0 h
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have heq1 : (∫ s in (0 : ℝ)..h, u s * v' s) = stepK (j + 1) h := by
    rw [stepK_def]
  have heq2 : (∫ s in (0 : ℝ)..h, u' s * v s) =
      ((j + 1 : ℝ) / sukosdLambda) * stepK j h := by
    rw [stepK_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [u', v]
    ring
  rw [heq1, heq2] at hibp
  dsimp only [u, v] at hibp
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one, zero_pow (Nat.succ_ne_zero j),
    zero_mul, sub_zero] at hibp
  rw [hibp]
  ring

/-- Box enclosure $e^{-\lambda h} \frac{h^{j+1}}{j+1} \le K_j(h) \le \frac{h^{j+1}}{j+1}$
for `0 ≤ h`. -/
theorem stepK_box_bounds (j : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    Real.exp (-(sukosdLambda * h)) * (h ^ (j + 1) / (j + 1 : ℝ)) ≤ stepK j h ∧
      stepK j h ≤ h ^ (j + 1) / (j + 1 : ℝ) := by
  have hint_pow : IntervalIntegrable (fun s : ℝ ↦ s ^ j) volume 0 h :=
    (continuous_pow j).intervalIntegrable 0 h
  have hint_k : IntervalIntegrable
      (fun s : ℝ ↦ s ^ j * Real.exp (-(sukosdLambda * (h - s)))) volume 0 h :=
    (by fun_prop : Continuous fun s : ℝ ↦
      s ^ j * Real.exp (-(sukosdLambda * (h - s)))).intervalIntegrable 0 h
  have hpow_int : (∫ s in (0 : ℝ)..h, s ^ j) = h ^ (j + 1) / (j + 1 : ℝ) := by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero j), sub_zero]
  constructor
  · have hmono := intervalIntegral.integral_mono_on hh
      (hint_pow.const_mul (Real.exp (-(sukosdLambda * h)))) hint_k fun s hs ↦ by
      have hexp : Real.exp (-(sukosdLambda * h)) ≤ Real.exp (-(sukosdLambda * (h - s))) :=
        Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_posS, hs.1])
      have hsj : 0 ≤ s ^ j := pow_nonneg hs.1 j
      calc
        Real.exp (-(sukosdLambda * h)) * s ^ j
            ≤ Real.exp (-(sukosdLambda * (h - s))) * s ^ j := by gcongr
        _ = s ^ j * Real.exp (-(sukosdLambda * (h - s))) := by ring
    rw [intervalIntegral.integral_const_mul, hpow_int] at hmono
    exact hmono
  · have hmono := intervalIntegral.integral_mono_on hh hint_k hint_pow fun s hs ↦ by
      have hexp : Real.exp (-(sukosdLambda * (h - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg sukosdLambda_posS.le (sub_nonneg.mpr hs.2)))
      have hsj : 0 ≤ s ^ j := pow_nonneg hs.1 j
      nlinarith
    rw [hpow_int] at hmono
    exact hmono

/-- Validity predicate for precomputed `StepConsts`. -/
@[expose] def StepConstsValid (sc : StepConsts) : Prop :=
  let h : ℝ := (sc.hNum : ℝ) / sc.hDen
  0 < sc.hNum ∧ 0 < sc.hDen ∧
    0 ≤ sc.hIv.lo ∧ MemIv h sc.hIv ∧
    0 ≤ sc.hHalf.lo ∧ (∀ δ ∈ Set.Icc (0 : ℝ) (h / 2), MemIv δ sc.hHalf) ∧
    0 ≤ sc.e.lo ∧ MemIv (Real.exp (-(sukosdLambda * h))) sc.e ∧
    0 ≤ sc.k0.lo ∧ MemIv (stepK 0 h) sc.k0 ∧
    0 ≤ sc.k1.lo ∧ MemIv (stepK 1 h) sc.k1 ∧
    0 ≤ sc.k2.lo ∧ MemIv (stepK 2 h) sc.k2 ∧
    0 ≤ sc.k2h.lo ∧ MemIv (stepK 2 h / 2) sc.k2h ∧
    0 ≤ sc.k3h.lo ∧ MemIv (stepK 3 h / 2) sc.k3h

/-- Unfolding equation for `StepConstsValid`. -/
theorem StepConstsValid_def (sc : StepConsts) :
    StepConstsValid sc =
      (let h : ℝ := (sc.hNum : ℝ) / sc.hDen
      0 < sc.hNum ∧ 0 < sc.hDen ∧
        0 ≤ sc.hIv.lo ∧ MemIv h sc.hIv ∧
        0 ≤ sc.hHalf.lo ∧ (∀ δ ∈ Set.Icc (0 : ℝ) (h / 2), MemIv δ sc.hHalf) ∧
        0 ≤ sc.e.lo ∧ MemIv (Real.exp (-(sukosdLambda * h))) sc.e ∧
        0 ≤ sc.k0.lo ∧ MemIv (stepK 0 h) sc.k0 ∧
        0 ≤ sc.k1.lo ∧ MemIv (stepK 1 h) sc.k1 ∧
        0 ≤ sc.k2.lo ∧ MemIv (stepK 2 h) sc.k2 ∧
        0 ≤ sc.k2h.lo ∧ MemIv (stepK 2 h / 2) sc.k2h ∧
        0 ≤ sc.k3h.lo ∧ MemIv (stepK 3 h / 2) sc.k3h) := rfl

private lemma memIv_recBox_of_ge {x : ℝ} {rec box c : Iv} (hx0 : 0 ≤ x)
    (hrec : MemIv x rec) (hbox : MemIv x box)
    (hc : ivInter ⟨maxInt 0 rec.lo, rec.hi⟩ box = some c) :
    0 ≤ c.lo ∧ MemIv x c := by
  have hclamp : MemIv x ⟨maxInt 0 rec.lo, rec.hi⟩ := by
    rw [MemIv_def] at hrec ⊢
    dsimp only
    rw [maxInt_eq, Int.cast_max, Int.cast_zero]
    refine ⟨?_, hrec.2⟩
    by_cases h0 : (0 : ℤ) ≤ rec.lo
    · have h0r : (0 : ℝ) ≤ (rec.lo : ℝ) := by exact_mod_cast h0
      rw [max_eq_right h0r]; exact hrec.1
    · push Not at h0
      have h0r : (rec.lo : ℝ) ≤ 0 := by exact_mod_cast h0.le
      rw [max_eq_left h0r, zero_div]; exact hx0
  have hmem := memIv_inter hclamp hbox hc
  rw [ivInter_def] at hc
  dsimp only at hc
  split_ifs at hc with hok
  · cases hc
    dsimp only
    have hc_lo : (0 : ℤ) ≤ maxInt (maxInt 0 rec.lo) box.lo := by
      rw [maxInt_eq, maxInt_eq]
      exact le_max_of_le_left (le_max_left 0 rec.lo)
    exact ⟨hc_lo, hmem⟩

private lemma memIv_half_box {x : ℝ} {a : Iv} (ha : 0 ≤ a.lo) (hx : MemIv x a) :
    0 ≤ floorDiv a.lo 2 ∧ MemIv (x / 2) ⟨floorDiv a.lo 2, ceilDiv a.hi 2⟩ := by
  have h2 : (0 : ℤ) < 2 := by decide
  refine ⟨by rw [floorDiv_def]; exact Int.ediv_nonneg ha (by decide), ?_, ?_⟩
  · have h1 := div_le_div_of_nonneg_right (floorDiv_le_div (a := a.lo) h2) ivScale_pos.le
    have h1' : (floorDiv a.lo 2 : ℝ) / ivScale ≤ ((a.lo : ℝ) / ivScale) / 2 := by
      refine h1.trans_eq ?_
      push_cast; ring
    have h2' : ((a.lo : ℝ) / ivScale) / 2 ≤ x / 2 := div_le_div_of_nonneg_right hx.1 (by norm_num)
    exact h1'.trans h2'
  · have h1 := div_le_div_of_nonneg_right (div_le_ceilDiv (a := a.hi) h2) ivScale_pos.le
    have h1' : ((a.hi : ℝ) / ivScale) / 2 ≤ (ceilDiv a.hi 2 : ℝ) / ivScale := by
      refine (by push_cast; ring : ((a.hi : ℝ) / ivScale) / 2 =
        ((a.hi : ℝ) / (2 : ℤ)) / ivScale).trans_le h1
    have h2' : x / 2 ≤ ((a.hi : ℝ) / ivScale) / 2 := div_le_div_of_nonneg_right hx.2 (by norm_num)
    exact h2'.trans h1'

private lemma memIv_kBox {j : ℕ} {h : ℝ} {e hPow : Iv} (hh : 0 ≤ h) (he_nn : 0 ≤ e.lo)
    (hh_nn : 0 ≤ hPow.lo) (he : MemIv (Real.exp (-(sukosdLambda * h))) e)
    (hhPow : MemIv (h ^ (j + 1)) hPow) :
    MemIv (stepK j h)
      ⟨floorDiv (e.lo * hPow.lo) (Int.ofNat (j + 1) * ivScale),
        ceilDiv hPow.hi (Int.ofNat (j + 1))⟩ := by
  have hbox := stepK_box_bounds j hh
  have hd1 : (0 : ℤ) < Int.ofNat (j + 1) * ivScale :=
    mul_pos (Int.natCast_pos.mpr (Nat.succ_pos j)) ivScale_int_pos
  have hd2 : (0 : ℤ) < Int.ofNat (j + 1) := Int.natCast_pos.mpr (Nat.succ_pos j)
  have hj_pos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
  have he_nn_r : 0 ≤ (e.lo : ℝ) / ivScale :=
    div_nonneg (by exact_mod_cast he_nn) ivScale_pos.le
  have hh_nn_r : 0 ≤ (hPow.lo : ℝ) / ivScale :=
    div_nonneg (by exact_mod_cast hh_nn) ivScale_pos.le
  constructor
  · have h1 := div_le_div_of_nonneg_right (floorDiv_le_div (a := e.lo * hPow.lo) hd1)
      ivScale_pos.le
    have h1_eq : ((e.lo * hPow.lo : ℤ) : ℝ) / (Int.ofNat (j + 1) * ivScale : ℤ) / ivScale =
        ((e.lo : ℝ) / ivScale) * (((hPow.lo : ℝ) / ivScale) / (j + 1 : ℝ)) := by
      simp only [Int.ofNat_eq_natCast]; push_cast
      field_simp [ivScale_pos.ne', hj_pos.ne']
    rw [h1_eq] at h1
    have hmul : ((e.lo : ℝ) / ivScale) * (((hPow.lo : ℝ) / ivScale) / (j + 1 : ℝ)) ≤
        Real.exp (-(sukosdLambda * h)) * (h ^ (j + 1) / (j + 1 : ℝ)) :=
      mul_le_mul he.1 (div_le_div_of_nonneg_right hhPow.1 hj_pos.le)
        (div_nonneg hh_nn_r hj_pos.le) (Real.exp_pos _).le
    exact h1.trans (hmul.trans hbox.1)
  · have h1 := div_le_div_of_nonneg_right (div_le_ceilDiv (a := hPow.hi) hd2) ivScale_pos.le
    have h1_eq : ((hPow.hi : ℝ) / (Int.ofNat (j + 1) : ℤ)) / ivScale =
        ((hPow.hi : ℝ) / ivScale) / (j + 1 : ℝ) := by
      simp only [Int.ofNat_eq_natCast]; push_cast; ring
    rw [h1_eq] at h1
    have hdiv : h ^ (j + 1) / (j + 1 : ℝ) ≤ ((hPow.hi : ℝ) / ivScale) / (j + 1 : ℝ) :=
      div_le_div_of_nonneg_right hhPow.2 hj_pos.le
    exact hbox.2.trans (hdiv.trans h1)

/-- Soundness of `makeStepConsts`. -/
theorem sound_makeStepConsts {hNum hDen : ℤ} {sc : StepConsts}
    (hsc : makeStepConsts hNum hDen = some sc) : StepConstsValid sc := by
  rw [makeStepConsts_def] at hsc
  dsimp only at hsc
  split_ifs at hsc with hpos
  · simp only [Bool.and_eq_true, bltInt_iff] at hpos
    rcases hpos with ⟨hhNum, hhDen⟩
    cases he : ivExpPt (-(146797 * hNum)) (100000 * hDen) with
    | none => simp only [Int.reduceNeg, neg_mul, he] at hsc; cases hsc
    | some e =>
        simp only [Int.reduceNeg, neg_mul, he] at hsc
        set hIv := ivFromRat hNum hDen
        set h2 := ivSq hIv
        set h3 := ivMulNN h2 hIv
        set h4 := ivMulNN h2 h2
        set k0Rec := ivMulNN ivInvLam (ivSub ⟨ivScale, ivScale⟩ e)
        set k0Box : Iv := ⟨floorDiv (e.lo * hIv.lo) ivScale, hIv.hi⟩
        cases hk0 : ivInter ⟨maxInt 0 k0Rec.lo, k0Rec.hi⟩ k0Box with
        | none => simp [hk0] at hsc
        | some k0 =>
            simp only [hk0] at hsc
            set k1Rec := ivMul ivInvLam (ivSub hIv k0)
            set k1Box : Iv := ⟨floorDiv (e.lo * h2.lo) (2 * ivScale), ceilDiv h2.hi 2⟩
            cases hk1 : ivInter ⟨maxInt 0 k1Rec.lo, k1Rec.hi⟩ k1Box with
            | none => simp [hk1] at hsc
            | some k1 =>
                simp only [hk1] at hsc
                set k2Rec := ivMul ivInvLam (ivSub h2 ⟨2 * k1.lo, 2 * k1.hi⟩)
                set k2Box : Iv := ⟨floorDiv (e.lo * h3.lo) (3 * ivScale), ceilDiv h3.hi 3⟩
                cases hk2 : ivInter ⟨maxInt 0 k2Rec.lo, k2Rec.hi⟩ k2Box with
                | none => simp [hk2] at hsc
                | some k2 =>
                    simp only [hk2] at hsc
                    set k3Rec := ivMul ivInvLam (ivSub h3 ⟨3 * k2.lo, 3 * k2.hi⟩)
                    set k3Box : Iv := ⟨floorDiv (e.lo * h4.lo) (4 * ivScale), ceilDiv h4.hi 4⟩
                    cases hk3 : ivInter ⟨maxInt 0 k3Rec.lo, k3Rec.hi⟩ k3Box with
                    | none => simp [hk3] at hsc
                    | some k3 =>
                        simp only [hk3, Option.some.injEq] at hsc
                        subst hsc
                        set h : ℝ := (hNum : ℝ) / hDen
                        have hh_pos : 0 < h :=
                          div_pos (by exact_mod_cast hhNum) (by exact_mod_cast hhDen)
                        have hh_nn : 0 ≤ h := hh_pos.le
                        have hhIv_mem : MemIv h hIv := memIv_ivFromRat hhDen
                        have hhIv_lo : 0 ≤ hIv.lo := by
                          dsimp only [hIv]
                          rw [ivFromRat_def, floorDiv_def]
                          exact Int.ediv_nonneg (mul_nonneg hhNum.le ivScale_int_pos.le) hhDen.le
                        have hhHalf_lo : 0 ≤ (⟨0, ceilDiv hIv.hi 2⟩ : Iv).lo := le_rfl
                        have hhHalf_mem : ∀ δ ∈ Set.Icc (0 : ℝ) (h / 2),
                            MemIv δ ⟨0, ceilDiv hIv.hi 2⟩ := by
                          intro δ hδ
                          refine ⟨by simp [zero_div, hδ.1], ?_⟩
                          have h1 : (hIv.hi : ℝ) / ivScale / 2 ≤
                              (ceilDiv hIv.hi 2 : ℝ) / ivScale := by
                            have hc := div_le_div_of_nonneg_right
                              (div_le_ceilDiv (a := hIv.hi) (by decide : (0 : ℤ) < 2))
                              ivScale_pos.le
                            exact (by push_cast; ring : (hIv.hi : ℝ) / ivScale / 2 =
                              ((hIv.hi : ℝ) / (2 : ℤ)) / ivScale).trans_le hc
                          have h2_le : h / 2 ≤ (hIv.hi : ℝ) / ivScale / 2 :=
                            div_le_div_of_nonneg_right hhIv_mem.2 (by norm_num)
                          exact hδ.2.trans (h2_le.trans h1)
                        have he_lo : 0 ≤ e.lo := ivExpPt_nonneg_lo he
                        have he_mem : MemIv (Real.exp (-(sukosdLambda * h))) e := by
                          have he' := (memIv_ivExpPt he).2
                          have harg : ((-(146797 * hNum) : ℤ) : ℝ) /
                              ((100000 * hDen : ℤ) : ℝ) = -(sukosdLambda * h) := by
                            dsimp only [h]
                            rw [sukosdLambda_def]
                            push_cast; ring
                          rwa [harg] at he'
                        have hh2_mem : MemIv (h ^ 2) h2 := memIv_sq hhIv_mem
                        have hh2_lo : 0 ≤ h2.lo := by
                          dsimp only [h2]
                          rw [ivSq_def]
                          have hble : bleInt 0 hIv.lo = true := (bleInt_iff 0 hIv.lo).mpr hhIv_lo
                          simp only [hble, ↓reduceIte, floorDiv_def]
                          exact Int.ediv_nonneg (mul_self_nonneg _) ivScale_int_pos.le
                        have hh3_mem : MemIv (h ^ 3) h3 := by
                          rw [show h ^ 3 = h ^ 2 * h by ring]
                          exact memIv_mulNN hh2_lo hhIv_lo hh2_mem hhIv_mem
                        have hh3_lo : 0 ≤ h3.lo := ivMulNN_nonneg_lo hh2_lo hhIv_lo
                        have hh4_mem : MemIv (h ^ 4) h4 := by
                          rw [show h ^ 4 = h ^ 2 * h ^ 2 by ring]
                          exact memIv_mulNN hh2_lo hh2_lo hh2_mem hh2_mem
                        have hh4_lo : 0 ≤ h4.lo := ivMulNN_nonneg_lo hh2_lo hh2_lo
                        have hinvLam_lo : 0 ≤ ivInvLam.lo := by rw [ivInvLam_def]; norm_num
                        have hk0_val := stepK_zero h
                        have hk0_nn := stepK_nonneg 0 hh_nn
                        have hk0_rec : MemIv (stepK 0 h) k0Rec := by
                          rw [hk0_val]
                          have h1_sub : MemIv (1 - Real.exp (-(sukosdLambda * h)))
                              (ivSub ⟨ivScale, ivScale⟩ e) :=
                            memIv_sub ⟨by simp [div_self ivScale_pos.ne'],
                              by simp [div_self ivScale_pos.ne']⟩ he_mem
                          have hsub_nn : 0 ≤ 1 - Real.exp (-(sukosdLambda * h)) :=
                            sub_nonneg.mpr (Real.exp_le_one_iff.mpr
                              (neg_nonpos.mpr (mul_nonneg sukosdLambda_posS.le hh_nn)))
                          exact memIv_mulNN_of_nonneg hinvLam_lo
                            (one_div_nonneg.mpr sukosdLambda_posS.le) hsub_nn memIv_ivInvLam h1_sub
                        have hk0_box : MemIv (stepK 0 h) k0Box := by
                          have hraw := memIv_kBox (j := 0) hh_nn he_lo hhIv_lo he_mem
                            (by simpa [pow_one] using hhIv_mem)
                          dsimp only [k0Box]
                          have hfloor_eq : floorDiv (e.lo * hIv.lo) (Int.ofNat 1 * ivScale) =
                              floorDiv (e.lo * hIv.lo) ivScale := by simp
                          have hceil_eq : ceilDiv hIv.hi (Int.ofNat 1) = hIv.hi := by
                            rw [ceilDiv_def]; simp
                          rwa [hfloor_eq, hceil_eq] at hraw
                        obtain ⟨hk0_lo, hk0_mem⟩ := memIv_recBox_of_ge hk0_nn hk0_rec hk0_box hk0
                        have hk1_nn := stepK_nonneg 1 hh_nn
                        have hk1_rec : MemIv (stepK 1 h) k1Rec := by
                          rw [stepK_succ 0 h]
                          simp only [Nat.cast_zero, zero_add, one_mul, pow_one]
                          exact memIv_mul memIv_ivInvLam (memIv_sub hhIv_mem hk0_mem)
                        have hk1_box : MemIv (stepK 1 h) k1Box :=
                          memIv_kBox (j := 1) hh_nn he_lo hh2_lo he_mem hh2_mem
                        obtain ⟨hk1_lo, hk1_mem⟩ := memIv_recBox_of_ge hk1_nn hk1_rec hk1_box hk1
                        have hk2_nn := stepK_nonneg 2 hh_nn
                        have hk2_rec : MemIv (stepK 2 h) k2Rec := by
                          rw [stepK_succ 1 h]
                          have h2k1 : MemIv (((1 : ℕ) + 1 : ℝ) * stepK 1 h)
                              ⟨2 * k1.lo, 2 * k1.hi⟩ := by
                            rw [MemIv_def] at hk1_mem ⊢
                            dsimp only
                            push_cast
                            simp_rw [mul_div_assoc]
                            norm_num
                            constructor <;>
                              [linarith [hk1_mem.1]; linarith [hk1_mem.2]]
                          exact memIv_mul memIv_ivInvLam (memIv_sub hh2_mem h2k1)
                        have hk2_box : MemIv (stepK 2 h) k2Box :=
                          memIv_kBox (j := 2) hh_nn he_lo hh3_lo he_mem hh3_mem
                        obtain ⟨hk2_lo, hk2_mem⟩ := memIv_recBox_of_ge hk2_nn hk2_rec hk2_box hk2
                        have hk3_nn := stepK_nonneg 3 hh_nn
                        have hk3_rec : MemIv (stepK 3 h) k3Rec := by
                          rw [stepK_succ 2 h]
                          have h3k2 : MemIv (((2 : ℕ) + 1 : ℝ) * stepK 2 h)
                              ⟨3 * k2.lo, 3 * k2.hi⟩ := by
                            rw [MemIv_def] at hk2_mem ⊢
                            dsimp only
                            push_cast
                            simp_rw [mul_div_assoc]
                            norm_num
                            constructor <;>
                              [linarith [hk2_mem.1]; linarith [hk2_mem.2]]
                          exact memIv_mul memIv_ivInvLam (memIv_sub hh3_mem h3k2)
                        have hk3_box : MemIv (stepK 3 h) k3Box :=
                          memIv_kBox (j := 3) hh_nn he_lo hh4_lo he_mem hh4_mem
                        obtain ⟨hk3_lo, hk3_mem⟩ := memIv_recBox_of_ge hk3_nn hk3_rec hk3_box hk3
                        obtain ⟨hk2h_lo, hk2h_mem⟩ := memIv_half_box hk2_lo hk2_mem
                        obtain ⟨hk3h_lo, hk3h_mem⟩ := memIv_half_box hk3_lo hk3_mem
                        exact ⟨hhNum, hhDen, hhIv_lo, hhIv_mem, hhHalf_lo, hhHalf_mem,
                          he_lo, he_mem, hk0_lo, hk0_mem, hk1_lo, hk1_mem,
                          hk2_lo, hk2_mem, hk2h_lo, hk2h_mem, hk3h_lo, hk3h_mem⟩

/-- Second-order Taylor remainder bound via double mean value theorem on `[a, b]`. -/
theorem taylor2_remainder_bound {a b m2 r2 : ℝ} (hab : a ≤ b)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ v ∈ Set.Icc a b, HasDerivAt f (f' v) v)
    (hf' : ∀ v ∈ Set.Icc a b, HasDerivAt f' (f'' v) v)
    (hf'' : ∀ v ∈ Set.Icc a b, |f'' v - m2| ≤ r2) :
    ∀ s ∈ Set.Icc (0 : ℝ) (b - a),
      |f (a + s) - (f a + s * f' a + (s ^ 2 / 2) * m2)| ≤ (s ^ 2 / 2) * r2 := by
  let φ : ℝ → ℝ := fun s ↦ f (a + s) - (f a + s * f' a + (s ^ 2 / 2) * m2)
  let φ' : ℝ → ℝ := fun s ↦ f' (a + s) - f' a - s * m2
  have hφ_d : ∀ u ∈ Set.Icc (0 : ℝ) (b - a), HasDerivAt φ (φ' u) u := by
    intro u hu
    have hau : a + u ∈ Set.Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hlin : HasDerivAt (fun t : ℝ ↦ a + t) 1 u := by
      simpa using (hasDerivAt_id u).const_add a
    have h1 := ((hf (a + u) hau).comp u hlin).sub
      ((((hasDerivAt_const u (f a)).add ((hasDerivAt_id u).mul_const (f' a))).add
        (((hasDerivAt_pow 2 u).div_const 2).mul_const m2)))
    refine h1.congr_deriv ?_
    dsimp only [φ']
    simp only [mul_one, zero_add, one_mul, Nat.cast_ofNat]
    ring
  have hφ'_d : ∀ u ∈ Set.Icc (0 : ℝ) (b - a), HasDerivAt φ' (f'' (a + u) - m2) u := by
    intro u hu
    have hau : a + u ∈ Set.Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hlin : HasDerivAt (fun t : ℝ ↦ a + t) 1 u := by
      simpa using (hasDerivAt_id u).const_add a
    have h1 := (((hf' (a + u) hau).comp u hlin).sub_const (f' a)).sub
      ((hasDerivAt_id u).mul_const m2)
    refine h1.congr_deriv ?_
    simp only [mul_one, one_mul]
  have hφ'_bd : ∀ u ∈ Set.Icc (0 : ℝ) (b - a), |φ' u| ≤ r2 * u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · dsimp only [φ']; simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ' (fun t ↦ f'' (a + t) - m2) hu_pos
        (fun t ht ↦ (hφ'_d t ⟨ht.1, ht.2.trans hu.2⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ hφ'_d t ⟨ht.1.le, ht.2.le.trans hu.2⟩)
      have hφ'0 : φ' 0 = 0 := by dsimp only [φ']; simp
      rw [hφ'0, sub_zero, sub_zero, eq_div_iff hu_pos.ne'] at hslope
      have hc_mem : a + c ∈ Set.Icc a b := ⟨by linarith [hc.1], by linarith [hc.2, hu.2]⟩
      rw [← hslope, abs_mul, abs_of_pos hu_pos]
      exact mul_le_mul_of_nonneg_right (hf'' (a + c) hc_mem) hu_pos.le
  let gPos : ℝ → ℝ := fun u ↦ (r2 / 2) * u ^ 2 - φ u
  let gNeg : ℝ → ℝ := fun u ↦ (r2 / 2) * u ^ 2 + φ u
  have hgPos_mono : MonotoneOn gPos (Set.Icc 0 (b - a)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (b - a)) ?_ ?_ ?_
    · intro u hu
      exact (((hasDerivAt_pow 2 u).const_mul (r2 / 2)).sub (hφ_d u hu)).continuousAt
        |>.continuousWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) (b - a) := interior_subset hu
      exact (((hasDerivAt_pow 2 u).const_mul (r2 / 2)).sub (hφ_d u hu')).differentiableAt
        |>.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) (b - a) := interior_subset hu
      have hd : HasDerivAt gPos (r2 * u - φ' u) u := by
        refine (((hasDerivAt_pow 2 u).const_mul (r2 / 2)).sub (hφ_d u hu')).congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      rw [hd.deriv]
      linarith [(abs_le.mp (hφ'_bd u hu')).2]
  have hgNeg_mono : MonotoneOn gNeg (Set.Icc 0 (b - a)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (b - a)) ?_ ?_ ?_
    · intro u hu
      exact (((hasDerivAt_pow 2 u).const_mul (r2 / 2)).add (hφ_d u hu)).continuousAt
        |>.continuousWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) (b - a) := interior_subset hu
      exact (((hasDerivAt_pow 2 u).const_mul (r2 / 2)).add (hφ_d u hu')).differentiableAt
        |>.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) (b - a) := interior_subset hu
      have hd : HasDerivAt gNeg (r2 * u + φ' u) u := by
        refine (((hasDerivAt_pow 2 u).const_mul (r2 / 2)).add (hφ_d u hu')).congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      rw [hd.deriv]
      linarith [(abs_le.mp (hφ'_bd u hu')).1]
  intro s hs
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (b - a) := ⟨le_rfl, sub_nonneg.mpr hab⟩
  have hgPos_0 : gPos 0 = 0 := by dsimp only [gPos, φ]; simp
  have hgNeg_0 : gNeg 0 = 0 := by dsimp only [gNeg, φ]; simp
  have hp := hgPos_mono h0_mem hs hs.1
  have hn := hgNeg_mono h0_mem hs hs.1
  rw [hgPos_0] at hp
  rw [hgNeg_0] at hn
  dsimp only [gPos, gNeg, φ] at hp hn
  have hr : r2 / 2 * s ^ 2 = s ^ 2 / 2 * r2 := by ring
  rw [abs_le]
  constructor <;> [linarith [hn, hr]; linarith [hp, hr]]

private lemma memIv_ode_coarse_core {a b : ℝ} (hab : a < b) {y q : ℝ → ℝ}
    {yA qBox eProd qProd : Iv}
    (hq_cont : ContinuousOn q (Set.Icc a b))
    (hy_eq : ∀ t ∈ Set.Icc a b,
      y t = Real.exp (-(sukosdLambda * (t - a))) * y a +
        ∫ s in (0 : ℝ)..(t - a), Real.exp (-(sukosdLambda * (t - a - s))) * q (a + s))
    (hyA : MemIv (y a) yA)
    (hq : ∀ v ∈ Set.Icc a b, MemIv (q v) qBox)
    (he_prod : MemIv (Real.exp (-(sukosdLambda * (b - a))) * y a) eProd)
    (hq_lo_prod : MemIv (stepK 0 (b - a) * ((qBox.lo : ℝ) / ivScale)) qProd)
    (hq_hi_prod : MemIv (stepK 0 (b - a) * ((qBox.hi : ℝ) / ivScale)) qProd) :
    ∀ t ∈ Set.Icc a b, MemIv (y t) (ivUnion yA (ivAdd eProd qProd)) := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hk0_pos : 0 < stepK 0 (b - a) := stepK_zero_pos (sub_pos.mpr hab)
  set rhsIv := ivAdd eProd qProd
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | _
  · exact memIv_union_left hyA
  · have hta_nn : 0 ≤ t - a := sub_nonneg.mpr ht.1
    have hta_le : t - a ≤ b - a := sub_le_sub_right ht.2 a
    have hk0_t_nn : 0 ≤ stepK 0 (t - a) := stepK_nonneg 0 hta_nn
    have hk0_t_le : stepK 0 (t - a) ≤ stepK 0 (b - a) := stepK_zero_le_stepK_zero hta_le
    set θ : ℝ := stepK 0 (t - a) / stepK 0 (b - a)
    have hθ_nn : 0 ≤ θ := div_nonneg hk0_t_nn hk0_pos.le
    have hθ_le1 : θ ≤ 1 := (div_le_one hk0_pos).mpr hk0_t_le
    have hint_const : ∀ C : ℝ,
        (∫ s in (0 : ℝ)..(t - a), Real.exp (-(sukosdLambda * (t - a - s))) * C) =
          stepK 0 (t - a) * C := fun C ↦ by
      rw [stepK_def, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun s _ ↦ by simp
    have hq_int : IntervalIntegrable
        (fun s ↦ Real.exp (-(sukosdLambda * (t - a - s))) * q (a + s)) volume 0 (t - a) := by
      have hcomp : ContinuousOn (fun s : ℝ ↦ q (a + s)) (Set.Icc 0 (t - a)) :=
        hq_cont.comp (continuous_const.add continuous_id).continuousOn
          fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
      exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        hcomp).intervalIntegrable_of_Icc hta_nn
    have hlo_int : stepK 0 (t - a) * ((qBox.lo : ℝ) / ivScale) ≤
        ∫ s in (0 : ℝ)..(t - a), Real.exp (-(sukosdLambda * (t - a - s))) * q (a + s) := by
      rw [← hint_const]
      refine intervalIntegral.integral_mono_on hta_nn
        ((by fun_prop : Continuous fun s : ℝ ↦
          Real.exp (-(sukosdLambda * (t - a - s))) * ((qBox.lo : ℝ) / ivScale)).intervalIntegrable
          0 (t - a))
        hq_int fun s hs ↦ ?_
      have has : a + s ∈ Set.Icc a b := ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
      exact mul_le_mul_of_nonneg_left (hq (a + s) has).1 (Real.exp_pos _).le
    have hhi_int :
        (∫ s in (0 : ℝ)..(t - a), Real.exp (-(sukosdLambda * (t - a - s))) * q (a + s)) ≤
          stepK 0 (t - a) * ((qBox.hi : ℝ) / ivScale) := by
      rw [← hint_const]
      refine intervalIntegral.integral_mono_on hta_nn hq_int
        ((by fun_prop : Continuous fun s : ℝ ↦
          Real.exp (-(sukosdLambda * (t - a - s))) * ((qBox.hi : ℝ) / ivScale)).intervalIntegrable
          0 (t - a))
        fun s hs ↦ ?_
      have has : a + s ∈ Set.Icc a b := ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
      exact mul_le_mul_of_nonneg_left (hq (a + s) has).2 (Real.exp_pos _).le
    have hexp_t : Real.exp (-(sukosdLambda * (t - a))) =
        (1 - θ) + θ * Real.exp (-(sukosdLambda * (b - a))) := by
      have hk0t : stepK 0 (t - a) = θ * stepK 0 (b - a) := (div_mul_cancel₀ _ hk0_pos.ne').symm
      have he_t := stepK_zero (t - a)
      have he_b := stepK_zero (b - a)
      have hlam_ne : sukosdLambda ≠ 0 := sukosdLambda_posS.ne'
      have h1 : Real.exp (-(sukosdLambda * (t - a))) = 1 - sukosdLambda * stepK 0 (t - a) := by
        rw [he_t]; field_simp [hlam_ne]; ring
      have h2 : Real.exp (-(sukosdLambda * (b - a))) = 1 - sukosdLambda * stepK 0 (b - a) := by
        rw [he_b]; field_simp [hlam_ne]; ring
      rw [h1, h2, hk0t]; ring
    have hk0t : stepK 0 (t - a) = θ * stepK 0 (b - a) := (div_mul_cancel₀ _ hk0_pos.ne').symm
    have hyt_lo : (1 - θ) * y a +
        θ * (Real.exp (-(sukosdLambda * (b - a))) * y a +
          stepK 0 (b - a) * ((qBox.lo : ℝ) / ivScale)) ≤ y t := by
      calc
        (1 - θ) * y a +
            θ * (Real.exp (-(sukosdLambda * (b - a))) * y a +
              stepK 0 (b - a) * ((qBox.lo : ℝ) / ivScale))
            = (1 - θ + θ * Real.exp (-(sukosdLambda * (b - a)))) * y a +
                θ * (stepK 0 (b - a) * ((qBox.lo : ℝ) / ivScale)) := by ring
        _ = (1 - θ + θ * Real.exp (-(sukosdLambda * (b - a)))) * y a +
              stepK 0 (t - a) * ((qBox.lo : ℝ) / ivScale) := by rw [← mul_assoc, ← hk0t]
        _ ≤ y t := by rw [hy_eq t ht, hexp_t]; linarith [hlo_int]
    have hyt_hi : y t ≤ (1 - θ) * y a +
        θ * (Real.exp (-(sukosdLambda * (b - a))) * y a +
          stepK 0 (b - a) * ((qBox.hi : ℝ) / ivScale)) := by
      calc
        y t ≤ (1 - θ + θ * Real.exp (-(sukosdLambda * (b - a)))) * y a +
              stepK 0 (t - a) * ((qBox.hi : ℝ) / ivScale) := by
            rw [hy_eq t ht, hexp_t]; linarith [hhi_int]
        _ = (1 - θ + θ * Real.exp (-(sukosdLambda * (b - a)))) * y a +
              θ * (stepK 0 (b - a) * ((qBox.hi : ℝ) / ivScale)) := by rw [← mul_assoc, ← hk0t]
        _ = (1 - θ) * y a +
              θ * (Real.exp (-(sukosdLambda * (b - a))) * y a +
                stepK 0 (b - a) * ((qBox.hi : ℝ) / ivScale)) := by ring
    have hrhs_lo : (rhsIv.lo : ℝ) / ivScale ≤
        Real.exp (-(sukosdLambda * (b - a))) * y a +
          stepK 0 (b - a) * ((qBox.lo : ℝ) / ivScale) := by
      dsimp only [rhsIv]
      rw [ivAdd_def, Int.cast_add, add_div]
      exact add_le_add he_prod.1 hq_lo_prod.1
    have hrhs_hi :
        Real.exp (-(sukosdLambda * (b - a))) * y a +
          stepK 0 (b - a) * ((qBox.hi : ℝ) / ivScale) ≤ (rhsIv.hi : ℝ) / ivScale := by
      dsimp only [rhsIv]
      rw [ivAdd_def, Int.cast_add, add_div]
      exact add_le_add he_prod.2 hq_hi_prod.2
    rw [ivUnion_def, MemIv_def]
    dsimp only
    rw [minInt_eq, maxInt_eq, Int.cast_min, Int.cast_max, div_min_eqS ivScale_pos.le,
      div_max_eqS ivScale_pos.le]
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le1
    have h_lo_conv :
        (min ((yA.lo : ℝ) / ivScale) ((rhsIv.lo : ℝ) / ivScale)) ≤
          (1 - θ) * y a + θ * (Real.exp (-(sukosdLambda * (b - a))) * y a +
            stepK 0 (b - a) * ((qBox.lo : ℝ) / ivScale)) := by
      have hm1 : min ((yA.lo : ℝ) / ivScale) ((rhsIv.lo : ℝ) / ivScale) ≤ y a :=
        (min_le_left _ _).trans hyA.1
      have hm2 : min ((yA.lo : ℝ) / ivScale) ((rhsIv.lo : ℝ) / ivScale) ≤
          Real.exp (-(sukosdLambda * (b - a))) * y a +
            stepK 0 (b - a) * ((qBox.lo : ℝ) / ivScale) :=
        (min_le_right _ _).trans hrhs_lo
      nlinarith
    have h_hi_conv :
        (1 - θ) * y a + θ * (Real.exp (-(sukosdLambda * (b - a))) * y a +
          stepK 0 (b - a) * ((qBox.hi : ℝ) / ivScale)) ≤
          max ((yA.hi : ℝ) / ivScale) ((rhsIv.hi : ℝ) / ivScale) := by
      have hm1 : y a ≤ max ((yA.hi : ℝ) / ivScale) ((rhsIv.hi : ℝ) / ivScale) :=
        hyA.2.trans (le_max_left _ _)
      have hm2 : Real.exp (-(sukosdLambda * (b - a))) * y a +
          stepK 0 (b - a) * ((qBox.hi : ℝ) / ivScale) ≤
          max ((yA.hi : ℝ) / ivScale) ((rhsIv.hi : ℝ) / ivScale) :=
        hrhs_hi.trans (le_max_right _ _)
      nlinarith
    exact ⟨h_lo_conv.trans hyt_lo, hyt_hi.trans h_hi_conv⟩

/-- Convex-combination enclosure for solutions of $y'(t) + \lambda y(t) = q(t)$ over `[a, b]`. -/
theorem memIv_ode_coarse {a b : ℝ} (hab : a < b) {y q : ℝ → ℝ}
    {yA qBox eIv k0Iv : Iv}
    (hq_cont : ContinuousOn q (Set.Icc a b))
    (hy_eq : ∀ t ∈ Set.Icc a b,
      y t = Real.exp (-(sukosdLambda * (t - a))) * y a +
        ∫ s in (0 : ℝ)..(t - a), Real.exp (-(sukosdLambda * (t - a - s))) * q (a + s))
    (hyA : MemIv (y a) yA)
    (hq : ∀ v ∈ Set.Icc a b, MemIv (q v) qBox)
    (he : MemIv (Real.exp (-(sukosdLambda * (b - a)))) eIv)
    (hk0 : MemIv (stepK 0 (b - a)) k0Iv) :
    ∀ t ∈ Set.Icc a b,
      MemIv (y t) (ivUnion yA (ivAdd (ivMul eIv yA) (ivMul k0Iv qBox))) := by
  have hqa := hq a ⟨le_rfl, hab.le⟩
  exact memIv_ode_coarse_core hab hq_cont hy_eq hyA hq (memIv_mul he hyA)
    (memIv_mul hk0 ⟨le_rfl, hqa.1.trans hqa.2⟩) (memIv_mul hk0 ⟨hqa.1.trans hqa.2, le_rfl⟩)

/-- Nonnegative-multiplication variant of `memIv_ode_coarse` matching `m0Coarse`. -/
theorem memIv_ode_coarseNN {a b : ℝ} (hab : a < b) {y q : ℝ → ℝ}
    {yA qBox eIv k0Iv : Iv}
    (he_lo : 0 ≤ eIv.lo) (hyA_lo : 0 ≤ yA.lo) (hk0_lo : 0 ≤ k0Iv.lo) (hq_lo : 0 ≤ qBox.lo)
    (hq_cont : ContinuousOn q (Set.Icc a b))
    (hy_eq : ∀ t ∈ Set.Icc a b,
      y t = Real.exp (-(sukosdLambda * (t - a))) * y a +
        ∫ s in (0 : ℝ)..(t - a), Real.exp (-(sukosdLambda * (t - a - s))) * q (a + s))
    (hyA : MemIv (y a) yA)
    (hq : ∀ v ∈ Set.Icc a b, MemIv (q v) qBox)
    (he : MemIv (Real.exp (-(sukosdLambda * (b - a)))) eIv)
    (hk0 : MemIv (stepK 0 (b - a)) k0Iv) :
    ∀ t ∈ Set.Icc a b,
      MemIv (y t) (ivUnion yA (ivAdd (ivMulNN eIv yA) (ivMulNN k0Iv qBox))) := by
  have hqa := hq a ⟨le_rfl, hab.le⟩
  exact memIv_ode_coarse_core hab hq_cont hy_eq hyA hq (memIv_mulNN he_lo hyA_lo he hyA)
    (memIv_mulNN hk0_lo hq_lo hk0 ⟨le_rfl, hqa.1.trans hqa.2⟩)
    (memIv_mulNN hk0_lo hq_lo hk0 ⟨hqa.1.trans hqa.2, le_rfl⟩)

/-- Midpoint MVT hull enclosure over `[a, b]`. -/
theorem memIv_midpoint_hull_mvt {a b : ℝ} (hab : a ≤ b) {y y' : ℝ → ℝ}
    {yA yB hHalf ypBox : Iv}
    (hy_d : ∀ t ∈ Set.Icc a b, HasDerivAt y (y' t) t)
    (hyA : MemIv (y a) yA) (hyB : MemIv (y b) yB)
    (hyp : ∀ t ∈ Set.Icc a b, MemIv (y' t) ypBox)
    (hhHalf : ∀ δ ∈ Set.Icc (0 : ℝ) ((b - a) / 2), MemIv δ hHalf) :
    ∀ t ∈ Set.Icc a b,
      MemIv (y t) (ivUnion (ivAdd yA (ivMul hHalf ypBox)) (ivSub yB (ivMul hHalf ypBox))) := by
  intro t ht
  by_cases hmid : t ≤ (a + b) / 2
  · refine memIv_union_left ?_
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · have h0 := memIv_mul (hhHalf 0 ⟨le_rfl, by linarith⟩) (hyp a ⟨le_rfl, hab⟩)
      rw [show y a = y a + 0 * y' a by ring]
      exact memIv_add hyA h0
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y y' hat
        (fun s hs ↦ (hy_d s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
        (fun s hs ↦ hy_d s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      rw [eq_div_iff (sub_pos.mpr hat).ne'] at hslope
      have hyt : y t = y a + (t - a) * y' c := by linarith
      have hδ : t - a ∈ Set.Icc (0 : ℝ) ((b - a) / 2) := ⟨by linarith, by linarith⟩
      have hc_mem : c ∈ Set.Icc a b := ⟨hc.1.le, hc.2.le.trans ht.2⟩
      rw [hyt]
      exact memIv_add hyA (memIv_mul (hhHalf (t - a) hδ) (hyp c hc_mem))
  · refine memIv_union_right ?_
    rcases eq_or_lt_of_le ht.2 with htb_eq | htb
    · have h0 := memIv_mul (hhHalf 0 ⟨le_rfl, by linarith⟩) (hyp b ⟨hab, le_rfl⟩)
      rw [htb_eq, show y b = y b - 0 * y' b by ring]
      exact memIv_sub hyB h0
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y y' htb
        (fun s hs ↦ (hy_d s ⟨ht.1.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt)
        (fun s hs ↦ hy_d s ⟨ht.1.trans hs.1.le, hs.2.le⟩)
      rw [eq_div_iff (sub_pos.mpr htb).ne'] at hslope
      have hyt : y t = y b - (b - t) * y' c := by linarith
      have hδ : b - t ∈ Set.Icc (0 : ℝ) ((b - a) / 2) := ⟨by linarith, by linarith⟩
      have hc_mem : c ∈ Set.Icc a b := ⟨ht.1.trans hc.1.le, hc.2.le⟩
      rw [hyt]
      exact memIv_sub hyB (memIv_mul (hhHalf (b - t) hδ) (hyp c hc_mem))

/-- Second-order trapezoid upper bound $\int_a^b f(t)\,dt \le \frac{b-a}{2}(f(a)+f(b)) +
\frac{(b-a)^2}{8}(U - L)$ whenever $L \le f' \le U$ on $[a, b]$. -/
theorem trapezoid_bound_of_deriv_memIcc {a b L U : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf_d : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc a b, L ≤ f' t ∧ f' t ≤ U) :
    ∫ t in a..b, f t ≤ ((b - a) / 2) * (f a + f b) + ((b - a) ^ 2 / 8) * (U - L) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hf_cont : ContinuousOn f (Set.Icc a b) := fun t ht ↦
    (hf_d t ht).continuousAt.continuousWithinAt
  obtain ⟨c0, hc0, hslope0⟩ := exists_hasDerivAt_eq_slope f f' hab hf_cont
    fun t ht ↦ hf_d t ⟨ht.1.le, ht.2.le⟩
  set s : ℝ := (f b - f a) / (b - a)
  have hs_mem : L ≤ s ∧ s ≤ U := by
    rw [← hslope0]
    exact hf' c0 ⟨hc0.1.le, hc0.2.le⟩
  set U' : ℝ := U - s
  set L' : ℝ := L - s
  have hU'_nn : 0 ≤ U' := sub_nonneg.mpr hs_mem.2
  have hL'_np : L' ≤ 0 := sub_nonpos.mpr hs_mem.1
  have hUL_eq : U' - L' = U - L := by dsimp only [U', L']; ring
  let ℓ : ℝ → ℝ := fun t ↦ f a + s * (t - a)
  let J : ℝ → ℝ := fun t ↦ f t - ℓ t
  have hℓ_cont : Continuous ℓ := by dsimp [ℓ]; fun_prop
  have hJ_cont : ContinuousOn J (Set.Icc a b) := hf_cont.sub hℓ_cont.continuousOn
  have hℓ_int : IntervalIntegrable ℓ volume a b := hℓ_cont.intervalIntegrable a b
  have hJ_int : IntervalIntegrable J volume a b := hJ_cont.intervalIntegrable_of_Icc hab.le
  have hℓ_val : ∫ t in a..b, ℓ t = ((b - a) / 2) * (f a + f b) := by
    let F : ℝ → ℝ := fun t ↦ f a * (t - a) + (s / 2) * (t - a) ^ 2
    have hF_d : ∀ t ∈ Set.uIcc a b, HasDerivAt F (ℓ t) t := by
      intro t _
      have hlin : HasDerivAt (fun r : ℝ ↦ r - a) 1 t := (hasDerivAt_id t).sub_const a
      refine (((hlin.const_mul (f a)).add ((hlin.pow 2).const_mul (s / 2)))).congr_deriv ?_
      dsimp only [ℓ]; simp only [Nat.cast_ofNat]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d hℓ_int]
    dsimp only [F, s]
    simp only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, sub_zero]
    field_simp [hba.ne']
    ring
  have hJ_le_a : ∀ t ∈ Set.Icc a b, J t ≤ U' * (t - a) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · dsimp only [J, ℓ]; simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hat
        (hf_cont.mono (Set.Icc_subset_Icc le_rfl ht.2))
        fun r hr ↦ hf_d r ⟨hr.1.le, hr.2.le.trans ht.2⟩
      rw [eq_div_iff (sub_pos.mpr hat).ne'] at hslope
      have hcU : f' c ≤ U := (hf' c ⟨hc.1.le, hc.2.le.trans ht.2⟩).2
      have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1
      dsimp only [J, ℓ, U']
      nlinarith
  have hJ_le_b : ∀ t ∈ Set.Icc a b, J t ≤ (-L') * (b - t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with htb_eq | htb
    · dsimp only [J, ℓ, s]
      rw [htb_eq]
      have : f a + (f b - f a) / (b - a) * (b - a) = f b := by
        field_simp [hba.ne']; ring
      linarith
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' htb
        (hf_cont.mono (Set.Icc_subset_Icc ht.1 le_rfl))
        fun r hr ↦ hf_d r ⟨ht.1.trans hr.1.le, hr.2.le⟩
      rw [eq_div_iff (sub_pos.mpr htb).ne'] at hslope
      have hLc : L ≤ f' c := (hf' c ⟨ht.1.trans hc.1.le, hc.2.le⟩).1
      have hbt : 0 ≤ b - t := sub_nonneg.mpr ht.2
      have hℓb : ℓ t = f b - s * (b - t) := by
        dsimp only [ℓ, s]; field_simp [hba.ne']; ring
      dsimp only [J, L']
      rw [hℓb]
      nlinarith
  have hJ_int_le : ∫ t in a..b, J t ≤ ((b - a) ^ 2 / 8) * (U - L) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr (by linarith : L' ≤ U')) with h0 | hpos
    · have hU'0 : U' = 0 := by linarith
      have hJ_np : ∀ t ∈ Set.Icc a b, J t ≤ (0 : ℝ) := fun t ht ↦ by
        have := hJ_le_a t ht
        rw [hU'0, zero_mul] at this
        exact this
      have hmono := intervalIntegral.integral_mono_on hab.le hJ_int
        (continuous_const.intervalIntegrable a b) hJ_np
      rw [intervalIntegral.integral_zero] at hmono
      have hUL0 : ((b - a) ^ 2 / 8) * (U - L) = 0 := by rw [← hUL_eq, ← h0, mul_zero]
      linarith [hmono, hUL0]
    · set c : ℝ := a + (-L' / (U' - L')) * (b - a)
      have hac : a ≤ c := by
        have h1 : 0 ≤ -L' / (U' - L') := div_nonneg (neg_nonneg.mpr hL'_np) hpos.le
        dsimp only [c]; linarith [mul_nonneg h1 hba.le]
      have hcb : c ≤ b := by
        have h1 : -L' / (U' - L') ≤ 1 := (div_le_one hpos).mpr (by linarith)
        dsimp only [c]; nlinarith
      have hJ_ac : IntervalIntegrable J volume a c :=
        (hJ_cont.mono (Set.Icc_subset_Icc le_rfl hcb)).intervalIntegrable_of_Icc hac
      have hJ_cb : IntervalIntegrable J volume c b :=
        (hJ_cont.mono (Set.Icc_subset_Icc hac le_rfl)).intervalIntegrable_of_Icc hcb
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hJ_ac hJ_cb
      have hleft : ∫ t in a..c, J t ≤ (U' / 2) * (c - a) ^ 2 := by
        let G : ℝ → ℝ := fun t ↦ (U' / 2) * (t - a) ^ 2
        have hG_d : ∀ t ∈ Set.uIcc a c, HasDerivAt G (U' * (t - a)) t := by
          intro t _
          have hlin : HasDerivAt (fun r : ℝ ↦ r - a) 1 t := (hasDerivAt_id t).sub_const a
          refine ((hlin.pow 2).const_mul (U' / 2)).congr_deriv ?_
          simp only [Nat.cast_ofNat]; ring
        have hG_int : IntervalIntegrable (fun t ↦ U' * (t - a)) volume a c :=
          (by fun_prop : Continuous fun t : ℝ ↦ U' * (t - a)).intervalIntegrable a c
        have hmono := intervalIntegral.integral_mono_on hac hJ_ac hG_int
          fun t ht ↦ hJ_le_a t ⟨ht.1, ht.2.trans hcb⟩
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d hG_int] at hmono
        dsimp only [G] at hmono
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          sub_zero] at hmono
        exact hmono
      have hright : ∫ t in c..b, J t ≤ ((-L') / 2) * (b - c) ^ 2 := by
        let G : ℝ → ℝ := fun t ↦ -(((-L') / 2) * (b - t) ^ 2)
        have hG_d : ∀ t ∈ Set.uIcc c b, HasDerivAt G ((-L') * (b - t)) t := by
          intro t _
          have hlin : HasDerivAt (fun r : ℝ ↦ b - r) (-1) t :=
            ((hasDerivAt_id t).const_sub b).congr_deriv (by ring)
          refine (((hlin.pow 2).const_mul ((-L') / 2)).neg).congr_deriv ?_
          simp only [Nat.cast_ofNat]; ring
        have hG_int : IntervalIntegrable (fun t ↦ (-L') * (b - t)) volume c b :=
          (by fun_prop : Continuous fun t : ℝ ↦ (-L') * (b - t)).intervalIntegrable c b
        have hmono := intervalIntegral.integral_mono_on hcb hJ_cb hG_int
          fun t ht ↦ hJ_le_b t ⟨hac.trans ht.1, ht.2⟩
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d hG_int] at hmono
        dsimp only [G] at hmono
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          neg_zero, sub_neg_eq_add, zero_add] at hmono
        exact hmono
      have hca : c - a = (-L' / (U' - L')) * (b - a) := by dsimp only [c]; ring
      have hbc : b - c = (U' / (U' - L')) * (b - a) := by
        dsimp only [c]; field_simp [hpos.ne']; ring
      have halg : (U' / 2) * (c - a) ^ 2 + ((-L') / 2) * (b - c) ^ 2 =
          (U' * (-L') / (2 * (U' - L'))) * (b - a) ^ 2 := by
        rw [hca, hbc]; field_simp [hpos.ne']; ring
      have hamgm : U' * (-L') / (2 * (U' - L')) ≤ (U - L) / 8 := by
        have h4 : 4 * (U' * (-L')) ≤ (U' - L') ^ 2 := by nlinarith [sq_nonneg (U' + L')]
        rw [div_le_div_iff₀ (by positivity) (by norm_num), ← hUL_eq]
        nlinarith
      have hsum_le : (∫ t in a..b, J t) ≤ (U' * (-L') / (2 * (U' - L'))) * (b - a) ^ 2 := by
        linarith [hsplit, hleft, hright, halg]
      calc
        (∫ t in a..b, J t) ≤ (U' * (-L') / (2 * (U' - L'))) * (b - a) ^ 2 := hsum_le
        _ ≤ ((U - L) / 8) * (b - a) ^ 2 := by gcongr
        _ = ((b - a) ^ 2 / 8) * (U - L) := by ring
  have hf_split : (∫ t in a..b, f t) = (∫ t in a..b, J t) + ∫ t in a..b, ℓ t := by
    rw [← intervalIntegral.integral_add hJ_int hℓ_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [J]; ring
  linarith [hf_split, hJ_int_le, hℓ_val]

end StepConstantsAndAnalysisHelpers

end Papers.arxiv_1801_03055
