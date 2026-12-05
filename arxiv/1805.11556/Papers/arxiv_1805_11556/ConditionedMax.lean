module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Costa Santos Carreira, "The pre-commitment best-choice problem: exact finite-n formulas",
arXiv:1805.11556 (v2), https://arxiv.org/abs/1805.11556. Original paper copyright (c) 2018-2026
Marcos Costa Santos Carreira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_1805_11556.UniformOrder

/-!
# Conditioned Expected Remaining Maximum and Exact Round-1 Formulas

Conditional expectation of the remaining maximum `remMax r hr` given continuation up to round `r`
(`continueBefore k r`) for `n` i.i.d. `Uniform(0, 1)` draws, formalizing the selection effect
discussed in Section 1 ("A note on a previous version", `PreCommitment.tex`, lines 100–114):
conditioning on continuation (i.e. that the overall maximum has not yet appeared) strictly raises
the expected remaining maximum above `(n - r) / (n - r + 1)`, even though future draws remain
independent of past draws.

## Main declarations

* **Conditioned expected remaining maximum and continuation positivity**:
  `Papers.arxiv_1805_11556.condExpRemMax`, `condExpRemMax_def`,
  `condExpRemMax_eq_integral_cond`, `condExpRemMax_zero`, `condExpRemMax_eq_div_integral`,
  `measureReal_continueBefore_pos`, `measureReal_continueBefore_iid_eq`, and
  `measureReal_continueBefore_iid_pos`.
* **Chebyshev monotone-covariance strict inequality**:
  `Papers.arxiv_1805_11556.condExpRemMax_gt`, `condExpRemMax_eq_iid`,
  `integral_cond_remMax_iid_eq`, `condExpRemMax_iid_gt`, and `integral_cond_remMax_iid_gt`.
* **Exact closed form after round 1 (`r = 1`)**:
  `Papers.arxiv_1805_11556.measureReal_continueBefore_one_eq`,
  `integral_continueBefore_one_remMax`, `condExpRemMax_one_eq`, `condExpRemMax_one_iid_eq`,
  `condExpRemMax_one_sub_eq`, and `condExpRemMax_one_gt`.
* **Certified numerical evaluations (`n = 3, 5, 10`)**:
  `Papers.arxiv_1805_11556.condExpRemMax_one_three_opt_bounds`,
  `condExpRemMax_one_five_opt_bounds`, and `condExpRemMax_one_ten_opt_bounds`.

## Source correspondence

All references are to `PreCommitment.tex` (`arXiv:1805.11556v2`):

* Section 1 ("A note on a previous version", lines 100–114): `condExpRemMax`,
  `measureReal_continueBefore_pos`, `condExpRemMax_gt`, `condExpRemMax_iid_gt`, and
  `condExpRemMax_one_eq`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Interval

namespace Papers.arxiv_1805_11556

/-! ### Conditioned expected remaining maximum and continuation positivity -/

/-- Conditioned expected value of the remaining maximum `remMax r hr` given continuation up to
round `r` (`continueBefore k r`) under `stdUniformPi n`. -/
def condExpRemMax {n : ℕ} [NeZero n] (k : Fin n → ℝ) {r : ℕ} (hr : r < n) : ℝ :=
  (∫ x in {x : Fin n → ℝ | continueBefore k r x}, remMax r hr x ∂stdUniformPi n) /
    (stdUniformPi n).real {x : Fin n → ℝ | continueBefore k r x}

theorem condExpRemMax_def {n : ℕ} [NeZero n] (k : Fin n → ℝ) {r : ℕ} (hr : r < n) :
    condExpRemMax k hr =
      (∫ x in {x : Fin n → ℝ | continueBefore k r x}, remMax r hr x ∂stdUniformPi n) /
        (stdUniformPi n).real {x : Fin n → ℝ | continueBefore k r x} := by rfl

/-- `condExpRemMax k hr` equals the integral of `remMax r hr` under the conditioned probability
measure `(stdUniformPi n)[|{x | continueBefore k r x}]`. -/
theorem condExpRemMax_eq_integral_cond {n : ℕ} [NeZero n] (k : Fin n → ℝ) {r : ℕ} (hr : r < n) :
    condExpRemMax k hr =
      ∫ x, remMax r hr x ∂(stdUniformPi n)[|{x : Fin n → ℝ | continueBefore k r x}] := by
  rw [condExpRemMax_def, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    ← Measure.real_def, smul_eq_mul, inv_mul_eq_div]

/-- At `r = 0`, `condExpRemMax` reduces to the unconditional expected sample maximum
`n / (n + 1)`. -/
theorem condExpRemMax_zero {n : ℕ} [NeZero n] (k : Fin n → ℝ) (h0 : 0 < n) :
    condExpRemMax k h0 = (n : ℝ) / ((n : ℝ) + 1) := by
  have huniv : {x : Fin n → ℝ | continueBefore k 0 x} = Set.univ := by
    ext x; simp [continueBefore_zero]
  have hrem : (remMax 0 h0 : (Fin n → ℝ) → ℝ) = sampleMax := by
    ext x; exact remMax_zero h0 x
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [condExpRemMax_def, huniv, setIntegral_univ, Measure.real, measure_univ, ENNReal.toReal_one,
    div_one, hrem, integral_sampleMax_stdUniformPi]
  push_cast
  ring

private lemma condExpRemMax_weight_continuous {n : ℕ} (k : Fin n → ℝ) {r : ℕ} (hr : r < n) :
    Continuous fun t : ℝ ↦ ∏ j : Fin r, min (k ⟨j.1, by omega⟩) t :=
  continuous_finsetProd _ fun _ _ ↦ continuous_const.min continuous_id

/-- Ratio-of-integrals representation of `condExpRemMax k hr` for nonnegative prior thresholds
`k i ≥ 0` (`i < r`). -/
theorem condExpRemMax_eq_div_integral {n : ℕ} [NeZero n] {r : ℕ} (hr : r < n)
    {k : Fin n → ℝ} (hk0 : ∀ i : Fin n, (i : ℕ) < r → 0 ≤ k i) :
    condExpRemMax k hr =
      (∫ t in (0 : ℝ)..1, t * t ^ (n - r - 1) * ∏ j : Fin r, min (k ⟨j.1, by omega⟩) t) /
        (∫ t in (0 : ℝ)..1, t ^ (n - r - 1) * ∏ j : Fin r, min (k ⟨j.1, by omega⟩) t) := by
  have hnum := integral_continueBefore_mul_remMax hr k hk0 (φ := id) measurable_id
    ⟨1, fun t ht ↦ by simpa [Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [ht.1], ht.2⟩⟩
  dsimp only [id] at hnum
  have hden := measureReal_continueBefore_eq_integral hr k hk0
  have hnr_ne : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_iff_lt.mpr hr)
  rw [condExpRemMax_def, hnum, hden]
  exact mul_div_mul_left _ _ hnr_ne

/-- Strict positivity of the continuation probability up to round `r` whenever all prior
thresholds `k i` (`i < r`) are strictly positive. -/
theorem measureReal_continueBefore_pos {n : ℕ} [NeZero n] {r : ℕ} (hr : r < n)
    {k : Fin n → ℝ} (hk_pos : ∀ i : Fin n, (i : ℕ) < r → 0 < k i) :
    0 < (stdUniformPi n).real {x : Fin n → ℝ | continueBefore k r x} := by
  have hk0 : ∀ i : Fin n, (i : ℕ) < r → 0 ≤ k i := fun i hi ↦ (hk_pos i hi).le
  rw [measureReal_continueBefore_eq_integral hr k hk0]
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr)
  refine mul_pos hnr_pos ?_
  let f : ℝ → ℝ := fun t ↦ t ^ (n - r - 1) * ∏ j : Fin r, min (k ⟨j.1, by omega⟩) t
  have hf_cont : Continuous f := (continuous_pow _).mul (condExpRemMax_weight_continuous k hr)
  refine intervalIntegral.integral_pos zero_lt_one hf_cont.continuousOn (fun t ht ↦ ?_)
    ⟨1, Set.right_mem_Icc.mpr zero_le_one, ?_⟩
  · have ht0 : 0 ≤ t := ht.1.le
    refine mul_nonneg (pow_nonneg ht0 _) (Finset.prod_nonneg fun j _ ↦ ?_)
    exact le_min (hk0 _ (by exact j.2)) ht0
  · refine mul_pos (by simp) (Finset.prod_pos fun j _ ↦ ?_)
    exact lt_min (hk_pos _ (by exact j.2)) one_pos

/-! ### Chebyshev monotone-covariance strict inequality and i.i.d. transfer -/

private lemma integrableOn_prod_Ioc_zero_one {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IntegrableOn (fun z : ℝ × ℝ ↦ f z.1 * g z.2) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hcont : Continuous (fun z : ℝ × ℝ ↦ f z.1 * g z.2) :=
    (hf.comp continuous_fst).mul (hg.comp continuous_snd)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma chebyshev_prod_Ioc_integral_eq {w p : ℝ → ℝ}
    (hw : Continuous w) (hp : Continuous p) :
    let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
    let S : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1
    let F : ℝ × ℝ → ℝ := fun z ↦ (z.1 - z.2) * (w z.1 - w z.2) * p z.1 * p z.2
    IntegrableOn F S μ ∧
      ∫ z in S, F z ∂μ =
        2 * ((∫ t in Set.Ioc (0 : ℝ) 1, t * p t * w t) * (∫ t in Set.Ioc (0 : ℝ) 1, p t) -
          (∫ t in Set.Ioc (0 : ℝ) 1, p t * w t) * (∫ t in Set.Ioc (0 : ℝ) 1, t * p t)) := by
  intro μ S F
  have htp : Continuous fun t : ℝ ↦ t * p t := continuous_id.mul hp
  have hpw : Continuous fun t : ℝ ↦ p t * w t := hp.mul hw
  have htpw : Continuous fun t : ℝ ↦ t * p t * w t := htp.mul hw
  let f₁ : ℝ × ℝ → ℝ := fun z ↦ (z.1 * p z.1 * w z.1) * p z.2
  let f₂ : ℝ × ℝ → ℝ := fun z ↦ (z.1 * p z.1) * (p z.2 * w z.2)
  let f₃ : ℝ × ℝ → ℝ := fun z ↦ (p z.1 * w z.1) * (z.2 * p z.2)
  let f₄ : ℝ × ℝ → ℝ := fun z ↦ p z.1 * (z.2 * p z.2 * w z.2)
  have hf₁ : IntegrableOn f₁ S μ := integrableOn_prod_Ioc_zero_one htpw hp
  have hf₂ : IntegrableOn f₂ S μ := integrableOn_prod_Ioc_zero_one htp hpw
  have hf₃ : IntegrableOn f₃ S μ := integrableOn_prod_Ioc_zero_one hpw htp
  have hf₄ : IntegrableOn f₄ S μ := integrableOn_prod_Ioc_zero_one hp htpw
  have hF_eq : ∀ z, F z = f₁ z - f₂ z - f₃ z + f₄ z := fun z ↦ by
    dsimp [F, f₁, f₂, f₃, f₄]; ring
  have hf₁₂ : IntegrableOn (fun z ↦ f₁ z - f₂ z) S μ := hf₁.sub hf₂
  have hf₁₂₃ : IntegrableOn (fun z ↦ f₁ z - f₂ z - f₃ z) S μ := hf₁₂.sub hf₃
  refine ⟨?_, ?_⟩
  · rw [show F = fun z ↦ (f₁ z - f₂ z - f₃ z) + f₄ z from funext hF_eq]
    exact hf₁₂₃.add hf₄
  · calc ∫ z in S, F z ∂μ
        = ∫ z in S, (f₁ z - f₂ z - f₃ z) + f₄ z ∂μ := by
            congr 1; funext z; exact hF_eq z
      _ = (∫ z in S, f₁ z - f₂ z - f₃ z ∂μ) + ∫ z in S, f₄ z ∂μ :=
            integral_add hf₁₂₃ hf₄
      _ = ((∫ z in S, f₁ z - f₂ z ∂μ) - ∫ z in S, f₃ z ∂μ) + ∫ z in S, f₄ z ∂μ := by
            rw [integral_sub hf₁₂ hf₃]
      _ = ((∫ z in S, f₁ z ∂μ) - ∫ z in S, f₂ z ∂μ - ∫ z in S, f₃ z ∂μ) +
            ∫ z in S, f₄ z ∂μ := by
            rw [integral_sub hf₁ hf₂]
      _ = _ := by
            have h1 : ∫ z in S, f₁ z ∂μ =
                (∫ t in Set.Ioc (0 : ℝ) 1, t * p t * w t) * (∫ t in Set.Ioc (0 : ℝ) 1, p t) :=
              setIntegral_prod_mul (fun t ↦ t * p t * w t) p (Set.Ioc 0 1) (Set.Ioc 0 1)
            have h2 : ∫ z in S, f₂ z ∂μ =
                (∫ t in Set.Ioc (0 : ℝ) 1, t * p t) * (∫ t in Set.Ioc (0 : ℝ) 1, p t * w t) :=
              setIntegral_prod_mul (fun t ↦ t * p t) (fun t ↦ p t * w t)
                (Set.Ioc 0 1) (Set.Ioc 0 1)
            have h3 : ∫ z in S, f₃ z ∂μ =
                (∫ t in Set.Ioc (0 : ℝ) 1, p t * w t) * (∫ t in Set.Ioc (0 : ℝ) 1, t * p t) :=
              setIntegral_prod_mul (fun t ↦ p t * w t) (fun t ↦ t * p t)
                (Set.Ioc 0 1) (Set.Ioc 0 1)
            have h4 : ∫ z in S, f₄ z ∂μ =
                (∫ t in Set.Ioc (0 : ℝ) 1, p t) * (∫ t in Set.Ioc (0 : ℝ) 1, t * p t * w t) :=
              setIntegral_prod_mul p (fun t ↦ t * p t * w t) (Set.Ioc 0 1) (Set.Ioc 0 1)
            rw [h1, h2, h3, h4]
            ring

/-- **Chebyshev's monotone-covariance strict inequality**: for any round `1 ≤ r < n` and strictly
positive prior thresholds `k i > 0` (`i < r`), the conditional expected remaining maximum
`condExpRemMax k hr` is strictly greater than the unconditional expected maximum
`(n - r) / (n - r + 1)` of `n - r` draws. -/
theorem condExpRemMax_gt {n r : ℕ} [NeZero n] (hr1 : 1 ≤ r) (hr : r < n)
    {k : Fin n → ℝ} (hk_pos : ∀ i : Fin n, (i : ℕ) < r → 0 < k i) :
    ((n - r : ℕ) : ℝ) / (((n - r : ℕ) : ℝ) + 1) < condExpRemMax k hr := by
  have hk0 : ∀ i : Fin n, (i : ℕ) < r → 0 ≤ k i := fun i hi ↦ (hk_pos i hi).le
  let w : ℝ → ℝ := fun t ↦ ∏ j : Fin r, min (k ⟨j.1, by omega⟩) t
  let p : ℝ → ℝ := fun t ↦ t ^ (n - r - 1)
  have hw_cont : Continuous w := condExpRemMax_weight_continuous k hr
  have hp_cont : Continuous p := continuous_pow _
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let S : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1
  let I00 : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, p t
  let I10 : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, t * p t
  let I01 : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, p t * w t
  let I11 : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, t * p t * w t
  have hI00_eq : I00 = 1 / ((n - r : ℕ) : ℝ) := by
    have h := integral_pow (a := (0 : ℝ)) (b := 1) (n - r - 1)
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    have hexp : n - r - 1 + 1 = n - r := Nat.sub_add_cancel (Nat.sub_pos_of_lt hr)
    have hcast : ((n - r - 1 : ℕ) : ℝ) + 1 = ((n - r : ℕ) : ℝ) := by exact_mod_cast hexp
    simpa [I00, p, hexp, hcast, zero_pow (Nat.sub_ne_zero_iff_lt.mpr hr)] using h
  have hI10_eq : I10 = 1 / (((n - r : ℕ) : ℝ) + 1) := by
    have hexp : n - r - 1 + 1 = n - r := Nat.sub_add_cancel (Nat.sub_pos_of_lt hr)
    have hfn : (fun t : ℝ ↦ t * p t) = fun t ↦ t ^ (n - r) := by
      ext t; dsimp [p]; rw [← pow_succ', hexp]
    have h := integral_pow (a := (0 : ℝ)) (b := 1) (n - r)
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    rw [show I10 = ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (n - r) by simp only [I10, hfn], h]
    simp [zero_pow (Nat.succ_ne_zero _)]
  have hI00_pos : 0 < I00 := by
    rw [hI00_eq]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr))
  have hI01_pos : 0 < I01 := by
    have hpos := measureReal_continueBefore_pos hr hk_pos
    rw [measureReal_continueBefore_eq_integral hr k hk0,
      intervalIntegral.integral_of_le zero_le_one] at hpos
    have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr)
    exact pos_of_mul_pos_right hpos hnr_pos.le
  have hcond_eq : condExpRemMax k hr = I11 / I01 := by
    rw [condExpRemMax_eq_div_integral hr hk0,
      intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
  have huncond_eq : ((n - r : ℕ) : ℝ) / (((n - r : ℕ) : ℝ) + 1) = I10 / I00 := by
    rw [hI00_eq, hI10_eq]
    have hnr_ne : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_iff_lt.mpr hr)
    have hnr1_ne : ((n - r : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  let F : ℝ × ℝ → ℝ := fun z ↦ (z.1 - z.2) * (w z.1 - w z.2) * p z.1 * p z.2
  obtain ⟨hF_int, hF_eval⟩ := chebyshev_prod_Ioc_integral_eq hw_cont hp_cont
  have hw_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → w a ≤ w b := fun {a b} ha hab ↦ by
    refine Finset.prod_le_prod₀ (fun j _ ↦ le_min (hk0 _ (by exact j.2)) ha) fun j _ ↦ ?_
    exact min_le_min_left _ hab
  have hF_nonneg : 0 ≤ᵐ[μ.restrict S] F := by
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun z hz ↦ ?_
    have hs0 : 0 ≤ z.1 := hz.1.1.le
    have ht0 : 0 ≤ z.2 := hz.2.1.le
    have hprod_nonneg : 0 ≤ (z.1 - z.2) * (w z.1 - w z.2) := by
      rcases le_total z.1 z.2 with hst | hts
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hst)
          (sub_nonpos.mpr (hw_mono hs0 hst))
      · exact mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr (hw_mono ht0 hts))
    exact mul_nonneg (mul_nonneg hprod_nonneg (pow_nonneg hs0 _)) (pow_nonneg ht0 _)
  have hfin_ne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr1⟩, Finset.mem_univ _⟩
  let kmin : ℝ := Finset.univ.inf' hfin_ne fun j : Fin r ↦ k ⟨j.1, by omega⟩
  have hkmin_pos : 0 < kmin := (Finset.lt_inf'_iff hfin_ne).mpr fun j _ ↦ hk_pos _ (by exact j.2)
  let c : ℝ := min 1 kmin
  have hc_pos : 0 < c := lt_min one_pos hkmin_pos
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc_le_k : ∀ j : Fin r, c ≤ k ⟨j.1, by omega⟩ := fun j ↦
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  let B : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) (c / 2) ×ˢ Set.Ioo (c / 2) 1
  have hB_sub : B ⊆ S := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs_lt⟩, ⟨ht_gt, ht1⟩⟩
    exact ⟨⟨hs0, hs_lt.le.trans (by linarith)⟩, ⟨by linarith, ht1.le⟩⟩
  have hB_pos : ∀ z ∈ B, 0 < F z := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs_lt⟩, ⟨ht_gt, ht1⟩⟩
    have hst : s - t < 0 := by linarith
    have hws : w s = s ^ r := by
      calc w s = ∏ _j : Fin r, s := Finset.prod_congr rfl fun j _ ↦
            min_eq_right (hs_lt.le.trans (by linarith [hc_le_k j]))
        _ = s ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hwt_ge : (c / 2) ^ r ≤ w t := by
      calc (c / 2) ^ r = ∏ _j : Fin r, (c / 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ w t := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
            le_min (by linarith [hc_le_k j]) ht_gt.le
    have hpow_lt : s ^ r < (c / 2) ^ r := pow_lt_pow_left₀ hs_lt hs0.le (by omega)
    have hw_sub : w s - w t < 0 := by linarith
    have hps : 0 < p s := pow_pos hs0 _
    have hpt : 0 < p t := pow_pos (by linarith) _
    exact mul_pos (mul_pos (mul_pos_of_neg_of_neg hst hw_sub) hps) hpt
  have hB_meas_pos : 0 < μ B := by
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hsupp_pos : 0 < μ (Function.support F ∩ S) :=
    hB_meas_pos.trans_le
      (measure_mono fun z hz ↦ ⟨Function.mem_support.mpr (hB_pos z hz).ne', hB_sub hz⟩)
  have hF_pos : 0 < ∫ z in S, F z ∂μ :=
    (setIntegral_pos_iff_support_of_nonneg_ae hF_nonneg hF_int).mpr hsupp_pos
  rw [hF_eval] at hF_pos
  rw [huncond_eq, hcond_eq, div_lt_div_iff₀ hI00_pos hI01_pos]
  linarith

/-- For any `n` i.i.d. `Uniform(0, 1)` random variables on `(Ω, P)`, the continuation probability
up to round `r` equals `(stdUniformPi n).real {x | continueBefore k r x}`. -/
theorem measureReal_continueBefore_iid_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (k : Fin n → ℝ) (r : ℕ) :
    P.real {ω | continueBefore k r (fun i ↦ a i ω)} =
      (stdUniformPi n).real {x : Fin n → ℝ | continueBefore k r x} := by
  have hpi := hasLaw_eval_stdUniformPi ha_indep ha_law
  have hm := measurableSet_continueBefore k r
  rw [Measure.real, Measure.real, ← hpi.map_eq,
    Measure.map_apply_of_aemeasurable hpi.aemeasurable hm]
  rfl

/-- For any `n` i.i.d. `Uniform(0, 1)` random variables on `(Ω, P)`, the continuation probability
up to round `r < n` is strictly positive whenever `k i > 0` for all `i < r`. -/
theorem measureReal_continueBefore_iid_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {r : ℕ} (hr : r < n) {k : Fin n → ℝ} (hk_pos : ∀ i : Fin n, (i : ℕ) < r → 0 < k i) :
    0 < P.real {ω | continueBefore k r (fun i ↦ a i ω)} := by
  rw [measureReal_continueBefore_iid_eq ha_indep ha_law]
  exact measureReal_continueBefore_pos hr hk_pos

/-- Conditional expectation of the remaining maximum given continuation up to round `r` for `n`
i.i.d. `Uniform(0, 1)` random variables on `(Ω, P)` equals `condExpRemMax k hr`. -/
theorem condExpRemMax_eq_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (k : Fin n → ℝ) {r : ℕ} (hr : r < n) :
    (∫ ω in {ω | continueBefore k r (fun i ↦ a i ω)}, remMax r hr (fun i ↦ a i ω) ∂P) /
      P.real {ω | continueBefore k r (fun i ↦ a i ω)} = condExpRemMax k hr := by
  have hpi := hasLaw_eval_stdUniformPi ha_indep ha_law
  have hm := measurableSet_continueBefore k r
  have hint :
      (∫ x in {x : Fin n → ℝ | continueBefore k r x}, remMax r hr x ∂stdUniformPi n) =
        ∫ ω in {ω | continueBefore k r (fun i ↦ a i ω)}, remMax r hr (fun i ↦ a i ω) ∂P := by
    rw [← hpi.map_eq]
    exact setIntegral_map hm
      ((measurable_remMax r hr).aestronglyMeasurable.mono_measure (le_of_eq hpi.map_eq))
      hpi.aemeasurable
  rw [condExpRemMax_def, hint, measureReal_continueBefore_iid_eq ha_indep ha_law]

/-- Integral against the conditioned probability measure `P[|{ω | continueBefore k r ...}]`
for `n` i.i.d. `Uniform(0, 1)` random variables on `(Ω, P)` equals `condExpRemMax k hr`. -/
theorem integral_cond_remMax_iid_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (k : Fin n → ℝ) {r : ℕ} (hr : r < n) :
    ∫ ω, remMax r hr (fun i ↦ a i ω) ∂P[|{ω | continueBefore k r (fun i ↦ a i ω)}] =
      condExpRemMax k hr := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def,
    smul_eq_mul, inv_mul_eq_div, condExpRemMax_eq_iid ha_indep ha_law]

/-- **Chebyshev's monotone-covariance strict inequality on `(Ω, P)`**: for `n` i.i.d.
`Uniform(0, 1)` draws on `(Ω, P)`, `1 ≤ r < n`, and `k i > 0` for `i < r`, the conditional
expected remaining maximum exceeds `(n - r) / (n - r + 1)`. -/
theorem condExpRemMax_iid_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i : Fin n, (i : ℕ) < r → 0 < k i) :
    ((n - r : ℕ) : ℝ) / (((n - r : ℕ) : ℝ) + 1) <
      (∫ ω in {ω | continueBefore k r (fun i ↦ a i ω)}, remMax r hr (fun i ↦ a i ω) ∂P) /
        P.real {ω | continueBefore k r (fun i ↦ a i ω)} := by
  rw [condExpRemMax_eq_iid ha_indep ha_law]
  exact condExpRemMax_gt hr1 hr hk_pos

/-- Form of `condExpRemMax_iid_gt` stated directly in terms of the conditioned measure
`P[|{ω | continueBefore k r (fun i ↦ a i ω)}]`. -/
theorem integral_cond_remMax_iid_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i : Fin n, (i : ℕ) < r → 0 < k i) :
    ((n - r : ℕ) : ℝ) / (((n - r : ℕ) : ℝ) + 1) <
      ∫ ω, remMax r hr (fun i ↦ a i ω) ∂P[|{ω | continueBefore k r (fun i ↦ a i ω)}] := by
  rw [integral_cond_remMax_iid_eq ha_indep ha_law]
  exact condExpRemMax_gt hr1 hr hk_pos

/-! ### Exact closed form after round 1 (`r = 1`) -/

private lemma integral_pow_mul_min_zero_one (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ t in (0 : ℝ)..1, t ^ m * min c t =
      c ^ (m + 2) / ((m : ℝ) + 2) + c * (1 - c ^ (m + 1)) / ((m : ℝ) + 1) := by
  let f : ℝ → ℝ := fun t ↦ t ^ m * min c t
  have hf_cont : Continuous f := (continuous_pow m).mul (continuous_const.min continuous_id)
  have hsplit : (∫ t in (0 : ℝ)..1, f t) = (∫ t in (0 : ℝ)..c, f t) + ∫ t in c..1, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 c) (hf_cont.intervalIntegrable c 1)).symm
  have hleft : (∫ t in (0 : ℝ)..c, f t) = c ^ (m + 2) / ((m : ℝ) + 2) := by
    have hcongr : (∫ t in (0 : ℝ)..c, f t) = ∫ t in (0 : ℝ)..c, t ^ (m + 1) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hc0] at ht
      simp only [f, min_eq_right ht.2, pow_succ]
    rw [hcongr, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  have hright : (∫ t in c..1, f t) = c * (1 - c ^ (m + 1)) / ((m : ℝ) + 1) := by
    have hcongr : (∫ t in c..1, f t) = ∫ t in c..1, c * t ^ m := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hc1] at ht
      simp only [f, min_eq_left ht.1, mul_comm]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow, one_pow]
    ring
  change (∫ t in (0 : ℝ)..1, f t) = _
  rw [hsplit, hleft, hright]

/-- Exact round-1 continuation probability `PC(n, 1) = k 0 - k 0 ^ n / n` for `1 < n` and
`k 0 ∈ [0, 1]`. -/
theorem measureReal_continueBefore_one_eq {n : ℕ} [NeZero n] (h1 : 1 < n)
    {k : Fin n → ℝ} (hk0 : 0 ≤ k 0) (hk1 : k 0 ≤ 1) :
    (stdUniformPi n).real {x : Fin n → ℝ | continueBefore k 1 x} =
      k 0 - k 0 ^ n / (n : ℝ) := by
  have hk_all : ∀ i : Fin n, (i : ℕ) < 1 → 0 ≤ k i := fun i hi ↦ by
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
    simpa [hi0] using hk0
  rw [measureReal_continueBefore_eq_integral h1 k hk_all]
  have hprod : ∀ t : ℝ, (∏ j : Fin 1, min (k ⟨j.1, by omega⟩) t) = min (k 0) t := fun t ↦ by
    simp
  simp_rw [hprod]
  rw [Nat.sub_sub, show 1 + 1 = 2 by rfl, integral_pow_mul_min_zero_one (n - 2) hk0 hk1]
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega)]; ring
  have hcast3 : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; ring
  have hn2_add1 : n - 2 + 1 = n - 1 := by omega
  have hn2_add2 : n - 2 + 2 = n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h1.ne')
  rw [hcast1, hcast2, hcast3, hn2_add1, hn2_add2]
  have hpow : k 0 * k 0 ^ (n - 1) = k 0 ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  field_simp
  rw [mul_sub, mul_one, mul_assoc (n : ℝ) (k 0), hpow]
  ring

/-- Exact numerator integral for the conditioned remaining maximum after round 1 (`r = 1`),
for `1 < n` and `k 0 ∈ [0, 1]`. -/
theorem integral_continueBefore_one_remMax {n : ℕ} [NeZero n] (h1 : 1 < n)
    {k : Fin n → ℝ} (hk0 : 0 ≤ k 0) (hk1 : k 0 ≤ 1) :
    ∫ x in {x : Fin n → ℝ | continueBefore k 1 x}, remMax 1 h1 x ∂stdUniformPi n =
      ((n - 1 : ℝ) / (n + 1 : ℝ)) * k 0 ^ (n + 1) +
        k 0 * ((n - 1 : ℝ) / (n : ℝ)) * (1 - k 0 ^ n) := by
  have hk_all : ∀ i : Fin n, (i : ℕ) < 1 → 0 ≤ k i := fun i hi ↦ by
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
    simpa [hi0] using hk0
  have hnum := integral_continueBefore_mul_remMax h1 k hk_all (φ := id) measurable_id
    ⟨1, fun t ht ↦ by simpa [Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [ht.1], ht.2⟩⟩
  dsimp only [id] at hnum
  have hcongr :
      (∫ t in (0 : ℝ)..1, t * t ^ (n - 1 - 1) * ∏ j : Fin 1, min (k ⟨j.1, by omega⟩) t) =
        ∫ t in (0 : ℝ)..1, t ^ (n - 1) * min (k 0) t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hpow : t * t ^ (n - 1 - 1) = t ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hprod : (∏ j : Fin 1, min (k ⟨j.1, by omega⟩) t) = min (k 0) t := by
      simp
    rw [hpow, hprod]
  rw [hnum, hcongr, integral_pow_mul_min_zero_one (n - 1) hk0 hk1]
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : ((n - 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 1 := by rw [hcast1]; ring
  have hcast3 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [hcast1]; ring
  have hn1_add1 : n - 1 + 1 = n := by omega
  have hn1_add2 : n - 1 + 2 = n + 1 := by omega
  rw [hcast2, hcast3, hcast1, hn1_add1, hn1_add2]
  ring

private lemma one_sub_pow_div_pos {n : ℕ} (h1 : 1 < n) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    0 < c - c ^ n / (n : ℝ) := by
  have hpow : c ^ n ≤ c := by
    calc c ^ n = c * c ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hc0.le hc1) hc0.le
      _ = c := mul_one c
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast h1
  have hn_pos : (0 : ℝ) < n := by linarith
  have hdiv : c ^ n / (n : ℝ) ≤ c / (n : ℝ) := div_le_div_of_nonneg_right hpow hn_pos.le
  have hlt : c / (n : ℝ) < c := div_lt_self hc0 hn_gt1
  linarith

/-- Exact closed form for `condExpRemMax k h1` after round 1 (`r = 1`), for `1 < n` and
`0 < k 0 ≤ 1`. -/
theorem condExpRemMax_one_eq {n : ℕ} [NeZero n] (h1 : 1 < n)
    {k : Fin n → ℝ} (hk0 : 0 < k 0) (hk1 : k 0 ≤ 1) :
    condExpRemMax k h1 =
      (((n - 1 : ℝ) / (n + 1 : ℝ)) * k 0 ^ (n + 1) +
        k 0 * ((n - 1 : ℝ) / (n : ℝ)) * (1 - k 0 ^ n)) / (k 0 - k 0 ^ n / (n : ℝ)) := by
  rw [condExpRemMax_def, integral_continueBefore_one_remMax h1 hk0.le hk1,
    measureReal_continueBefore_one_eq h1 hk0.le hk1]

/-- Exact closed form for the round-1 conditioned expected remaining maximum for `n` i.i.d.
`Uniform(0, 1)` random variables on `(Ω, P)`. -/
theorem condExpRemMax_one_iid_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (h1 : 1 < n) {k : Fin n → ℝ} (hk0 : 0 < k 0) (hk1 : k 0 ≤ 1) :
    (∫ ω in {ω | continueBefore k 1 (fun i ↦ a i ω)}, remMax 1 h1 (fun i ↦ a i ω) ∂P) /
      P.real {ω | continueBefore k 1 (fun i ↦ a i ω)} =
      (((n - 1 : ℝ) / (n + 1 : ℝ)) * k 0 ^ (n + 1) +
        k 0 * ((n - 1 : ℝ) / (n : ℝ)) * (1 - k 0 ^ n)) / (k 0 - k 0 ^ n / (n : ℝ)) := by
  rw [condExpRemMax_eq_iid ha_indep ha_law, condExpRemMax_one_eq h1 hk0 hk1]

/-- Exact excess of `condExpRemMax k h1` over the unconditional expectation `(n - 1) / n` after
round 1 (`r = 1`), giving an independent algebraic confirmation of strict positivity. -/
theorem condExpRemMax_one_sub_eq {n : ℕ} [NeZero n] (h1 : 1 < n)
    {k : Fin n → ℝ} (hk0 : 0 < k 0) (hk1 : k 0 ≤ 1) :
    condExpRemMax k h1 - (n - 1 : ℝ) / n =
      ((n - 1 : ℝ) * k 0 ^ n * ((n : ℝ) + 1 - n * k 0)) /
        (n ^ 2 * (n + 1 : ℝ) * (k 0 - k 0 ^ n / n)) := by
  rw [condExpRemMax_one_eq h1 hk0 hk1]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hden_ne : k 0 - k 0 ^ n / (n : ℝ) ≠ 0 := (one_sub_pow_div_pos h1 hk0 hk1).ne'
  have hden_eq : k 0 - k 0 ^ n / (n : ℝ) = ((n : ℝ) * k 0 - k 0 ^ n) / (n : ℝ) := by field_simp
  have hnk_ne : (n : ℝ) * k 0 - k 0 ^ n ≠ 0 := by
    intro h
    apply hden_ne
    rw [hden_eq, h, zero_div]
  rw [hden_eq]
  field_simp
  ring

/-- Independent algebraic confirmation of strict positivity `(n - 1) / n < condExpRemMax k h1`
after round 1 (`r = 1`) for `1 < n` and `0 < k 0 ≤ 1`. -/
theorem condExpRemMax_one_gt {n : ℕ} [NeZero n] (h1 : 1 < n)
    {k : Fin n → ℝ} (hk0 : 0 < k 0) (hk1 : k 0 ≤ 1) :
    (n - 1 : ℝ) / n < condExpRemMax k h1 := by
  rw [← sub_pos, condExpRemMax_one_sub_eq h1 hk0 hk1]
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast h1
  have hnum1 : 0 < (n - 1 : ℝ) := sub_pos.mpr hn_gt1
  have hnum2 : 0 < k 0 ^ n := pow_pos hk0 n
  have hnum3 : 0 < (n : ℝ) + 1 - n * k 0 := by nlinarith
  have hden : 0 < k 0 - k 0 ^ n / n := one_sub_pow_div_pos h1 hk0 hk1
  positivity

/-! ### Certified numerical bounds for `n = 3, 5, 10` -/

/-- Certified round-1 conditional expected remaining maximum for `n = 3` at optimal first
threshold `k 0 = 0.672608`: strictly above `2 / 3` and inside `(0.725, 0.726)`. -/
theorem condExpRemMax_one_three_opt_bounds {k : Fin 3 → ℝ} (hk : k 0 = 0.672608) :
    (2 : ℝ) / 3 < condExpRemMax k (by decide : 1 < 3) ∧
      (0.725 : ℝ) < condExpRemMax k (by decide : 1 < 3) ∧
      condExpRemMax k (by decide : 1 < 3) < 0.726 := by
  rw [condExpRemMax_one_eq (by decide : 1 < 3) (by norm_num [hk]) (by norm_num [hk]), hk]
  norm_num

/-- Certified round-1 conditional expected remaining maximum for `n = 5` at optimal first
threshold `k 0 = 0.8076`: strictly above `4 / 5` and inside `(0.824, 0.825)`. -/
theorem condExpRemMax_one_five_opt_bounds {k : Fin 5 → ℝ} (hk : k 0 = 0.8076) :
    (4 : ℝ) / 5 < condExpRemMax k (by decide : 1 < 5) ∧
      (0.824 : ℝ) < condExpRemMax k (by decide : 1 < 5) ∧
      condExpRemMax k (by decide : 1 < 5) < 0.825 := by
  rw [condExpRemMax_one_eq (by decide : 1 < 5) (by norm_num [hk]) (by norm_num [hk]), hk]
  norm_num

/-- Certified round-1 conditional expected remaining maximum for `n = 10` at optimal first
threshold `k 0 = 0.9056`: strictly above `9 / 10` and inside `(0.906, 0.907)`. -/
theorem condExpRemMax_one_ten_opt_bounds {k : Fin 10 → ℝ} (hk : k 0 = 0.9056) :
    (9 : ℝ) / 10 < condExpRemMax k (by decide : 1 < 10) ∧
      (0.906 : ℝ) < condExpRemMax k (by decide : 1 < 10) ∧
      condExpRemMax k (by decide : 1 < 10) < 0.907 := by
  rw [condExpRemMax_one_eq (by decide : 1 < 10) (by norm_num [hk]) (by norm_num [hk]), hk]
  norm_num

end Papers.arxiv_1805_11556
