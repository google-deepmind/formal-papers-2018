module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Costa Santos Carreira, "The pre-commitment best-choice problem: exact finite-n formulas",
arXiv:1805.11556 (v2), https://arxiv.org/abs/1805.11556. Original paper copyright (c) 2018-2026
Marcos Costa Santos Carreira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_1805_11556.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Uniform Product Measure, Sample Maximum, Fubini Identity, and False-Negative Probability

Probabilistic infrastructure for the pre-commitment full-information best-choice problem with
`n` i.i.d. `Uniform(0, 1)` draws (`arXiv:1805.11556v2`, `PreCommitment.tex`).

## Main declarations

* **Product uniform measure and i.i.d. transfer**: `Papers.arxiv_1805_11556.stdUniformPi`,
  `Papers.arxiv_1805_11556.stdUniformPi_def`,
  `Papers.arxiv_1805_11556.isProbabilityMeasure_stdUniformPi`,
  `Papers.arxiv_1805_11556.hasLaw_eval_stdUniformPi`,
  `Papers.arxiv_1805_11556.ae_mem_Ioc_stdUniformPi`,
  `Papers.arxiv_1805_11556.ae_injective_stdUniformPi`, and
  `Papers.arxiv_1805_11556.stdUniformPi_measurePreserving_perm`.
* **Sample maximum distribution**: `Papers.arxiv_1805_11556.hasLaw_sampleMax_stdUniformPi`,
  `Papers.arxiv_1805_11556.cdf_sampleMax_stdUniformPi`,
  `Papers.arxiv_1805_11556.measureReal_sampleMax_lt_stdUniformPi`,
  `Papers.arxiv_1805_11556.integral_sampleMax_stdUniformPi`, and
  `Papers.arxiv_1805_11556.integral_sampleMax_iid`.
* **Master Fubini / remaining-maximum integral identity**:
  `Papers.arxiv_1805_11556.continueBefore_iff_lt_min_remMax`,
  `Papers.arxiv_1805_11556.integral_continueBefore_mul_remMax`, and
  `Papers.arxiv_1805_11556.measureReal_continueBefore_eq_integral`.
* **Permutation symmetry and false-negative probability**:
  `Papers.arxiv_1805_11556.measureReal_winAt_add_falseNegAt_eq` and
  `Papers.arxiv_1805_11556.measureReal_falseNegAt_eq`.

## Source correspondence

All references are to `PreCommitment.tex` (`arXiv:1805.11556v2`):

* Sections 1–2 (lines 53–148): `stdUniformPi`, `hasLaw_sampleMax_stdUniformPi`,
  `cdf_sampleMax_stdUniformPi`, `measureReal_sampleMax_lt_stdUniformPi`,
  `integral_sampleMax_stdUniformPi`, `integral_sampleMax_iid`.
* Section 4, Eqs. (4)–(5) (lines 200–225): `continueBefore_iff_lt_min_remMax`,
  `integral_continueBefore_mul_remMax`, `measureReal_continueBefore_eq_integral`,
  `measureReal_falseNegAt_eq`, and `measureReal_winAt_add_falseNegAt_eq`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1805_11556

/-! ### Product uniform measure and i.i.d. transfer -/

/-- The canonical `n`-fold product of standard `Uniform(0, 1)` measures on `Fin n → ℝ`. -/
def stdUniformPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1

theorem stdUniformPi_def (n : ℕ) :
    stdUniformPi n = Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1 := by rfl

/-- The `n`-fold product uniform measure on `Fin n → ℝ` is a probability measure. -/
instance isProbabilityMeasure_stdUniformPi (n : ℕ) : IsProbabilityMeasure (stdUniformPi n) := by
  rw [stdUniformPi_def]
  infer_instance

/-- Any `n` independent `Uniform(0, 1)` random variables on `(Ω, P)` induce a tuple whose law
is `stdUniformPi n`. -/
theorem hasLaw_eval_stdUniformPi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω i ↦ a i ω) (stdUniformPi n) P := by
  rw [stdUniformPi_def]
  exact ha_indep.hasLaw_pi ha_law

/-- Almost every sample from `stdUniformPi n` has every coordinate in `Set.Ioc 0 1`. -/
theorem ae_mem_Ioc_stdUniformPi (n : ℕ) :
    ∀ᵐ x ∂stdUniformPi n, ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [stdUniformPi_def, ae_all_iff]
  exact fun i ↦ Measure.tendsto_eval_ae_ae.eventually
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure

/-- Almost every sample from `stdUniformPi n` has pairwise distinct coordinates. -/
theorem ae_injective_stdUniformPi (n : ℕ) :
    ∀ᵐ x ∂stdUniformPi n, Function.Injective x := by
  let _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    infer_instance
  have hne : ∀ᵐ x ∂stdUniformPi n, ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
    rw [stdUniformPi_def, ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
    · simpa only [Measure.infinitePi_eq_pi] using
        (TauCeti.Probability.ae_eval_ne_eval_infinitePi
          (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) hij).mono fun _ hx _ ↦ hx
  filter_upwards [hne] with x hx
  exact Function.injective_iff_pairwise_ne.mpr hx

/-- Coordinate permutations preserve `stdUniformPi n`. -/
theorem stdUniformPi_measurePreserving_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ σ) (stdUniformPi n) (stdUniformPi n) := by
  rw [stdUniformPi_def]
  convert measurePreserving_piCongrLeft
    (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) σ.symm using 1
  funext x i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-! ### Sample maximum distribution -/

/-- Under `stdUniformPi (m + 1)`, `sampleMax` has law `betaMeasure (m + 1) 1`. -/
theorem hasLaw_sampleMax_stdUniformPi (m : ℕ) :
    HasLaw (sampleMax (n := m + 1)) (betaMeasure (m + 1) 1) (stdUniformPi (m + 1)) where
  aemeasurable := (measurable_sampleMax (n := m + 1)).aemeasurable
  map_eq := by
    have hfun : (sampleMax (n := m + 1)) = TauCeti.orderStatistic (Fin.last m) :=
      funext sampleMax_eq_orderStatistic_last
    rw [stdUniformPi_def, hfun, TauCeti.Probability.map_orderStatistic_pi_uniformMeasure]
    congr 1; push_cast; ring

/-- The cumulative distribution function of `sampleMax` under `stdUniformPi (m + 1)` is `0` on
`(-∞, 0]`, `t ^ (m + 1)` on `[0, 1]`, and `1` on `[1, ∞)`. -/
theorem cdf_sampleMax_stdUniformPi (m : ℕ) (t : ℝ) :
    cdf ((stdUniformPi (m + 1)).map (sampleMax (n := m + 1))) t =
      if t ≤ 0 then 0 else if 1 ≤ t then 1 else t ^ (m + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [(hasLaw_sampleMax_stdUniformPi m).map_eq,
    TauCeti.Probability.cdf_betaMeasure_eq hm one_pos]
  split_ifs with h0 h1
  · exact TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hm.ne' 1 h0
  · exact TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hm.le one_pos h1
  · have ht0 : 0 ≤ t := (not_le.mp h0).le
    have ht1 : t ≤ 1 := (not_le.mp h1).le
    rw [TauCeti.regularizedIncompleteBeta_one_right hm ht0 ht1, ← Nat.cast_add_one,
      Real.rpow_natCast]

/-- For `t ∈ [0, 1]`, the probability that `sampleMax x < t` under `stdUniformPi (m + 1)` is
`t ^ (m + 1)`. -/
theorem measureReal_sampleMax_lt_stdUniformPi {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (stdUniformPi (m + 1)).real {x | sampleMax x < t} = t ^ (m + 1) := by
  have hset : {x : Fin (m + 1) → ℝ | sampleMax x < t} = Set.univ.pi fun _ ↦ Set.Iio t := by
    ext x
    simp [sampleMax_lt_iff]
  rw [hset, Measure.real, stdUniformPi_def, Measure.pi_pi,
    TauCeti.Probability.uniformMeasure_Iio zero_lt_one ht1]
  simp [ENNReal.toReal_ofReal ht0]

/-- The expected value of `sampleMax` under `stdUniformPi (m + 1)` is `(m + 1) / (m + 2)`. -/
theorem integral_sampleMax_stdUniformPi (m : ℕ) :
    ∫ x, sampleMax x ∂stdUniformPi (m + 1) = (m + 1 : ℝ) / (m + 2) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [(hasLaw_sampleMax_stdUniformPi m).integral_eq,
    TauCeti.Probability.integral_id_betaMeasure hm one_pos]
  ring

/-- The expected value of `sampleMax` for `m + 1` i.i.d. `Uniform(0, 1)` random variables on an
arbitrary measurable space `(Ω, P)` is `(m + 1) / (m + 2)`. -/
theorem integral_sampleMax_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {a : Fin (m + 1) → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∫ ω, sampleMax (fun i ↦ a i ω) ∂P = (m + 1 : ℝ) / (m + 2) := by
  have hpi := hasLaw_eval_stdUniformPi ha_indep ha_law
  rw [show (fun ω ↦ sampleMax (fun i ↦ a i ω)) = sampleMax ∘ (fun ω i ↦ a i ω) from rfl,
    hpi.integral_comp (measurable_sampleMax (n := m + 1)).aestronglyMeasurable,
    integral_sampleMax_stdUniformPi]

/-! ### Master Fubini / remaining-maximum integral identity -/

/-- Pointwise characterization of `continueBefore k r x` in terms of `remMax r hr x`: the game
continues to round `r` if and only if every prior draw `x i` (`i < r`) is strictly less than
`min (k i) (remMax r hr x)`. -/
theorem continueBefore_iff_lt_min_remMax {n : ℕ} [NeZero n] (k : Fin n → ℝ)
    {r : ℕ} (hr : r < n) (x : Fin n → ℝ) :
    continueBefore k r x ↔ ∀ i : Fin n, (i : ℕ) < r → x i < min (k i) (remMax r hr x) := by
  rw [continueBefore_def]
  constructor
  · intro h i hi
    have hle : sampleMax x ≤ remMax r hr x := by
      obtain ⟨j, hj⟩ := exists_eq_sampleMax x
      have hjr : r ≤ (j : ℕ) := by
        by_contra hlt
        exact (h j (Nat.lt_of_not_ge hlt)).2 hj
      rw [← hj]
      exact le_remMax hr x hjr
    have hlt_max : x i < sampleMax x := lt_of_le_of_ne (le_sampleMax x i) (h i hi).2
    exact lt_min (h i hi).1 (lt_of_lt_of_le hlt_max hle)
  · intro h i hi
    have hlt := h i hi
    refine ⟨lt_of_lt_of_le hlt (min_le_left _ _), ne_of_lt ?_⟩
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt (min_le_right _ _)) (remMax_le_sampleMax hr x)

private def prefixEquiv {n r : ℕ} (hr : r ≤ n) : {i : Fin n // (i : ℕ) < r} ≃ Fin r where
  toFun i := ⟨i.1.1, i.2⟩
  invFun j := ⟨⟨j.1, lt_of_lt_of_le j.2 hr⟩, j.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

private def suffixSuccEquiv {n r m : ℕ} (hm : n - r = m + 1) :
    Fin (m + 1) ≃ {i : Fin n // ¬((i : ℕ) < r)} where
  toFun j := ⟨⟨r + j.1, by have := j.2; omega⟩, by dsimp; omega⟩
  invFun i := ⟨i.1.1 - r, by have := i.1.2; have := i.2; omega⟩
  left_inv j := by ext; dsimp; omega
  right_inv i := by ext; dsimp; have := i.2; omega

private lemma remMax_piEquivPiSubtypeProd_symm {n r m : ℕ} (hr : r < n) (hm : n - r = m + 1)
    (y : {i : Fin n // (i : ℕ) < r} → ℝ) (z : {i : Fin n // ¬((i : ℕ) < r)} → ℝ) :
    remMax r hr
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ)
          (fun i : Fin n ↦ (i : ℕ) < r)).symm (y, z)) =
      sampleMax (fun j : Fin (m + 1) ↦ z (suffixSuccEquiv hm j)) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (fun i : Fin n ↦ (i : ℕ) < r)
  let e₂ := suffixSuccEquiv hm
  refine le_antisymm ?_ ?_
  · rw [remMax_le_iff]
    intro i hi
    have hnot : ¬((i : ℕ) < r) := Nat.not_lt.mpr hi
    have heval : e.symm (y, z) i = z ⟨i, hnot⟩ := by
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]
    have hidx : e₂ (e₂.symm ⟨i, hnot⟩) = ⟨i, hnot⟩ := e₂.apply_symm_apply _
    rw [heval, ← hidx]
    exact le_sampleMax (fun j : Fin (m + 1) ↦ z (e₂ j)) _
  · rw [sampleMax_le_iff]
    intro j
    have hnot : ¬(((e₂ j).1 : ℕ) < r) := (e₂ j).2
    have hge : r ≤ ((e₂ j).1 : ℕ) := Nat.le_of_not_lt hnot
    have heval : e.symm (y, z) (e₂ j).1 = z (e₂ j) := by
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]
    rw [← heval]
    exact le_remMax hr (e.symm (y, z)) hge

private lemma hasLaw_sampleMax_suffix {n r m : ℕ} (hm : n - r = m + 1) :
    HasLaw (fun z : {i : Fin n // ¬((i : ℕ) < r)} → ℝ ↦
        sampleMax (fun j : Fin (m + 1) ↦ z (suffixSuccEquiv hm j)))
      (betaMeasure ((n - r : ℕ) : ℝ) 1)
      (Measure.pi fun _ : {i : Fin n // ¬((i : ℕ) < r)} ↦
        TauCeti.Probability.uniformMeasure 0 1) := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let e₂ := suffixSuccEquiv hm
  have hmp₂ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₂.symm)
      (Measure.pi fun _ : {i : Fin n // ¬((i : ℕ) < r)} ↦ U) (stdUniformPi (m + 1)) := by
    rw [stdUniformPi_def]
    simpa using measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ U) e₂.symm
  have hlaw_pi : HasLaw (fun (z : {i : Fin n // ¬((i : ℕ) < r)} → ℝ) j ↦ z (e₂ j))
      (stdUniformPi (m + 1)) (Measure.pi fun _ ↦ U) := by
    have hfn : (fun (z : {i : Fin n // ¬((i : ℕ) < r)} → ℝ) j ↦ z (e₂ j)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₂.symm) := by
      funext z j
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [hfn]
    exact hmp₂.hasLaw
  have hlaw_max : HasLaw (sampleMax ∘ fun z j ↦ z (e₂ j)) (betaMeasure (m + 1) 1)
      (Measure.pi fun _ : {i : Fin n // ¬((i : ℕ) < r)} ↦ U) :=
    (hasLaw_sampleMax_stdUniformPi m).comp hlaw_pi
  rw [hm, Nat.cast_add, Nat.cast_one]
  exact hlaw_max

private lemma measureReal_pi_Iio_min {n r : ℕ} (hr : r ≤ n) (k : Fin n → ℝ)
    (hk0 : ∀ i : Fin n, (i : ℕ) < r → 0 ≤ k i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : {i : Fin n // (i : ℕ) < r} ↦
        TauCeti.Probability.uniformMeasure 0 1).real
      (Set.univ.pi fun i : {i : Fin n // (i : ℕ) < r} ↦ Set.Iio (min (k i.1) t)) =
      ∏ j : Fin r, min (k ⟨j.1, lt_of_lt_of_le j.2 hr⟩) t := by
  rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  have hprod : (∏ i : {i : Fin n // (i : ℕ) < r},
      (TauCeti.Probability.uniformMeasure 0 1 (Set.Iio (min (k i.1) t))).toReal) =
      ∏ i : {i : Fin n // (i : ℕ) < r}, min (k i.1) t := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hle1 : min (k i.1) t ≤ 1 := (min_le_right _ _).trans ht.2
    have hge0 : 0 ≤ min (k i.1) t := le_min (hk0 i.1 i.2) ht.1
    rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one hle1, sub_zero, sub_zero, div_one,
      ENNReal.toReal_ofReal hge0]
  rw [hprod]
  exact Fintype.prod_equiv (prefixEquiv hr) _ _ fun _ ↦ rfl

/-- Master Fubini integral identity for `continueBefore k r` against an arbitrary bounded
measurable function `φ` of the remaining maximum `remMax r hr x`. -/
theorem integral_continueBefore_mul_remMax {n : ℕ} [NeZero n] {r : ℕ} (hr : r < n)
    (k : Fin n → ℝ) (hk0 : ∀ i : Fin n, (i : ℕ) < r → 0 ≤ k i)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t| ≤ C) :
    ∫ x in {x : Fin n → ℝ | continueBefore k r x}, φ (remMax r hr x) ∂stdUniformPi n =
      ((n - r : ℕ) : ℝ) *
        ∫ t in (0 : ℝ)..1, φ t * t ^ (n - r - 1) * ∏ j : Fin r, min (k ⟨j.1, by omega⟩) t := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let p : Fin n → Prop := fun i ↦ (i : ℕ) < r
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p
  let μ₁ : Measure ({i : Fin n // p i} → ℝ) := Measure.pi fun _ ↦ U
  let μ₂ : Measure ({i : Fin n // ¬p i} → ℝ) := Measure.pi fun _ ↦ U
  let m : ℕ := n - r - 1
  have hm : n - r = m + 1 := by omega
  let e₂ := suffixSuccEquiv hm
  let f : (Fin n → ℝ) → ℝ :=
    {x : Fin n → ℝ | continueBefore k r x}.indicator fun x ↦ φ (remMax r hr x)
  have hmp_symm : MeasurePreserving e.symm (μ₁.prod μ₂) (stdUniformPi n) := by
    have hmp : MeasurePreserving e (stdUniformPi n) (μ₁.prod μ₂) := by
      rw [stdUniformPi_def]
      exact measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ U) p
    exact hmp.symm e
  have hcb_eq : ∀ y z, continueBefore k r (e.symm (y, z)) ↔
      ∀ i : {i : Fin n // p i}, y i < min (k i.1) (sampleMax (fun j : Fin (m + 1) ↦ z (e₂ j))) := by
    intro y z
    rw [continueBefore_iff_lt_min_remMax k hr, remMax_piEquivPiSubtypeProd_symm hr hm y z]
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · have heval : e.symm (y, z) i.1 = y i := by
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply,
          dite_eq_left i.2]
      simpa [heval] using h i.1 i.2
    · have heval : e.symm (y, z) i = y ⟨i, hi⟩ := by
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply,
          dite_eq_left (show p i from hi)]
      simpa [heval] using h ⟨i, hi⟩
  obtain ⟨C, hC⟩ := hφ_bdd
  have hf_int : Integrable f (stdUniformPi n) := by
    refine Integrable.of_bound
      ((hφ_meas.comp (measurable_remMax r hr)).aestronglyMeasurable.indicator
        (measurableSet_continueBefore k r)) (max C 0) ?_
    filter_upwards [ae_mem_Ioc_stdUniformPi n] with x hx
    obtain ⟨j, -, hj⟩ := exists_eq_remMax hr x
    have hrem_mem : remMax r hr x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← hj]
      exact Set.Ioc_subset_Icc_self (hx j)
    by_cases hcb : continueBefore k r x
    · have hmem : x ∈ {x : Fin n → ℝ | continueBefore k r x} := hcb
      simp only [f, Set.indicator_of_mem hmem, Real.norm_eq_abs]
      exact (hC _ hrem_mem).trans (le_max_left _ _)
    · have hnmem : x ∉ {x : Fin n → ℝ | continueBefore k r x} := hcb
      simp [f, Set.indicator_of_notMem hnmem]
  have hf_comp_int : Integrable (fun q ↦ f (e.symm q)) (μ₁.prod μ₂) :=
    (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).2 hf_int
  have hremZ_ae : ∀ᵐ z ∂μ₂, sampleMax (fun j : Fin (m + 1) ↦ z (e₂ j)) ∈ Set.Icc (0 : ℝ) 1 := by
    have hae : ∀ᵐ z ∂μ₂, ∀ i : {i : Fin n // ¬p i}, z i ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [ae_all_iff]
      exact fun i ↦ Measure.tendsto_eval_ae_ae.eventually
        TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    filter_upwards [hae] with z hz
    obtain ⟨j, hj⟩ := exists_eq_sampleMax (fun j : Fin (m + 1) ↦ z (e₂ j))
    rw [← hj]
    exact Set.Ioc_subset_Icc_self (hz (e₂ j))
  let g : ℝ → ℝ := fun t ↦ φ t * ∏ j : Fin r, min (k ⟨j.1, by omega⟩) t
  have hg_meas : Measurable g :=
    hφ_meas.mul (Finset.measurable_prod _ fun _ _ ↦ measurable_const.min measurable_id)
  have hinner : ∫ z, ∫ y, f (e.symm (y, z)) ∂μ₁ ∂μ₂ =
      ∫ z, g (sampleMax (fun j : Fin (m + 1) ↦ z (e₂ j))) ∂μ₂ := by
    refine integral_congr_ae ?_
    filter_upwards [hremZ_ae] with z hz
    set t := sampleMax (fun j : Fin (m + 1) ↦ z (e₂ j))
    let s : Set ({i : Fin n // p i} → ℝ) :=
      Set.univ.pi fun i : {i : Fin n // p i} ↦ Set.Iio (min (k i.1) t)
    have hs_meas : MeasurableSet s := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio
    have hind : (fun y ↦ f (e.symm (y, z))) = s.indicator (fun _ ↦ φ t) := by
      ext y
      by_cases hy : y ∈ s
      · have hcb : e.symm (y, z) ∈ {x : Fin n → ℝ | continueBefore k r x} :=
          (hcb_eq y z).2 fun i ↦ by simpa [s] using hy i (Set.mem_univ i)
        simp only [f, Set.indicator_of_mem hcb, Set.indicator_of_mem hy]
        exact congrArg φ (remMax_piEquivPiSubtypeProd_symm hr hm y z)
      · have hncb : e.symm (y, z) ∉ {x : Fin n → ℝ | continueBefore k r x} := fun hcb ↦
          hy fun i _ ↦ (hcb_eq y z).1 hcb i
        simp [f, Set.indicator_of_notMem hncb, Set.indicator_of_notMem hy]
    rw [hind, integral_indicator_const _ hs_meas, smul_eq_mul,
      measureReal_pi_Iio_min hr.le k hk0 hz]
    simp [g, t, mul_comm]
  rw [← integral_indicator (measurableSet_continueBefore k r)]
  change ∫ x, f x ∂stdUniformPi n = _
  rw [← hmp_symm.integral_comp' f, integral_prod_symm _ hf_comp_int, hinner]
  change ∫ z, (g ∘ fun z ↦ sampleMax fun j ↦ z (e₂ j)) z ∂μ₂ = _
  rw [(hasLaw_sampleMax_suffix hm).integral_comp hg_meas.aestronglyMeasurable]
  have ha_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr)
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha_pos one_pos g,
    beta_one_right ha_pos, one_div_one_div, smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  have hexp : (((n - r : ℕ) : ℝ) - 1) = ((n - r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.sub_pos_of_lt hr), Nat.cast_one]
  rw [sub_self, Real.rpow_zero, mul_one, hexp, Real.rpow_natCast, smul_eq_mul]
  simp only [g]
  ring

/-- Specialization of `integral_continueBefore_mul_remMax` with `φ = 1`, giving the exact
integral formula for `PC(n, r) = P(continueBefore k r)`. -/
theorem measureReal_continueBefore_eq_integral {n : ℕ} [NeZero n] {r : ℕ} (hr : r < n)
    (k : Fin n → ℝ) (hk0 : ∀ i : Fin n, (i : ℕ) < r → 0 ≤ k i) :
    (stdUniformPi n).real {x : Fin n → ℝ | continueBefore k r x} =
      ((n - r : ℕ) : ℝ) *
        ∫ t in (0 : ℝ)..1, t ^ (n - r - 1) * ∏ j : Fin r, min (k ⟨j.1, by omega⟩) t := by
  have h := integral_continueBefore_mul_remMax hr k hk0 (φ := fun _ ↦ (1 : ℝ))
    measurable_const ⟨1, fun _ _ ↦ by norm_num⟩
  simpa [setIntegral_one_eq_measureReal] using h

/-! ### Permutation symmetry and false-negative probability -/

private lemma measureReal_iUnion_ae_disjoint {ι α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (s : Finset ι) (E : ι → Set α) (hEm : ∀ i ∈ s, MeasurableSet (E i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (E i ∩ E j) = 0) :
    μ.real (⋃ i ∈ s, E i) = ∑ i ∈ s, μ.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha_m : MeasurableSet (E a) := hEm a (mem_insert_self _ _)
    have hs_m : MeasurableSet (⋃ i ∈ s, E i) :=
      Finset.measurableSet_biUnion s fun i hi ↦ hEm i (mem_insert_of_mem hi)
    have hinter : μ (E a ∩ ⋃ i ∈ s, E i) = 0 := by
      rw [Set.inter_iUnion₂]
      refine measure_biUnion_null_iff s.countable_toSet |>.2 fun i hi ↦ ?_
      exact hdisj a (mem_insert_self _ _) i (mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi has).symm
    have hUnion : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by simp
    rw [hUnion, measureReal_union₀ hs_m.nullMeasurableSet hinter
        (measure_ne_top μ _) (measure_ne_top μ _),
      ih (fun i hi ↦ hEm i (mem_insert_of_mem hi))
        (fun i hi j hj hij ↦ hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij),
      Finset.sum_insert has]

/-- By coordinate exchangeability on indices `j ≥ r`, the sum of the round-`r` win and
false-negative probabilities equals `P(continueBefore k r) / (n - r)`. -/
theorem measureReal_winAt_add_falseNegAt_eq {n : ℕ} [NeZero n] (k : Fin n → ℝ) (r : Fin n) :
    (stdUniformPi n).real {x | winAt k r x} + (stdUniformPi n).real {x | falseNegAt k r x} =
      (stdUniformPi n).real {x | continueBefore k r x} / ((n - (r : ℕ) : ℕ) : ℝ) := by
  let E : Fin n → Set (Fin n → ℝ) := fun j ↦ {x | continueBefore k r x ∧ x j = sampleMax x}
  have hEm : ∀ j : Fin n, MeasurableSet (E j) := fun j ↦
    (measurableSet_continueBefore k r).inter
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_sampleMax)
  have hEr : (stdUniformPi n).real {x | winAt k r x} +
      (stdUniformPi n).real {x | falseNegAt k r x} = (stdUniformPi n).real (E r) := by
    have hunion : {x : Fin n → ℝ | winAt k r x} ∪ {x | falseNegAt k r x} = E r := by
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, winAt_def, falseNegAt_def, E]
      constructor
      · rintro (⟨h1, -, h3⟩ | ⟨h1, -, h3⟩) <;> exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        rcases le_or_gt (k r) (x r) with hge | hlt
        · exact Or.inl ⟨h1, hge, h3⟩
        · exact Or.inr ⟨h1, hlt, h3⟩
    rw [← hunion, measureReal_union (disjoint_winAt_falseNegAt k r) (measurableSet_falseNegAt k r)]
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (r : ℕ) ≤ (j : ℕ)
  have hsymm : ∀ j ∈ s, (stdUniformPi n).real (E j) = (stdUniformPi n).real (E r) := by
    intro j hj
    have hrj : (r : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
    let σ : Equiv.Perm (Fin n) := Equiv.swap r j
    have hpre : (fun x : Fin n → ℝ ↦ x ∘ σ) ⁻¹' E r = E j := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, sampleMax_comp_perm,
        E, σ, Equiv.swap_apply_left]
      refine and_congr ?_ Iff.rfl
      rw [continueBefore_def, continueBefore_def]
      refine forall₂_congr fun i hi ↦ ?_
      have hir : i ≠ r := Fin.ne_of_lt hi
      have hij : i ≠ j := Fin.ne_of_lt (lt_of_lt_of_le hi hrj)
      simp [Equiv.swap_apply_of_ne_of_ne hir hij]
    have hmp := stdUniformPi_measurePreserving_perm σ
    rw [← hpre, Measure.real, Measure.real, hmp.measure_preimage (hEm r).nullMeasurableSet]
  have hcover : (⋃ j ∈ s, E j) = {x : Fin n → ℝ | continueBefore k r x} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Finset.mem_filter, Finset.mem_univ,
      true_and, E, s]
    constructor
    · rintro ⟨_, -, hcb, -⟩
      exact hcb
    · intro hcb
      obtain ⟨j, hj⟩ := exists_eq_sampleMax x
      have hjr : (r : ℕ) ≤ (j : ℕ) := by
        by_contra hlt
        exact ((continueBefore_def _ _ _).mp hcb j (Nat.lt_of_not_ge hlt)).2 hj
      exact ⟨j, hjr, hcb, hj⟩
  have hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → stdUniformPi n (E i ∩ E j) = 0 := by
    intro i _ j _ hij
    refine measure_mono_null (t := {x : Fin n → ℝ | ¬Function.Injective x}) ?_ ?_
    · rintro x ⟨⟨-, hi⟩, ⟨-, hj⟩⟩ hinj
      exact hij (hinj (hi.trans hj.symm))
    · simpa [ae_iff] using ae_injective_stdUniformPi n
  have hcard : s.card = n - (r : ℕ) := by
    rw [show s = Finset.univ.filter fun j : Fin n ↦ (r : ℕ) ≤ (j : ℕ) from rfl]
    have hbij : s.card = (Finset.Ico (r : ℕ) n).card := by
      refine Finset.card_bij (fun j _ ↦ (j : ℕ))
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  have hsum : ∑ j ∈ s, (stdUniformPi n).real (E j) =
      (stdUniformPi n).real {x : Fin n → ℝ | continueBefore k r x} := by
    rw [← hcover, measureReal_iUnion_ae_disjoint _ s E (fun j _ ↦ hEm j) hdisj]
  have hsum_eq : ∑ j ∈ s, (stdUniformPi n).real (E j) =
      ((n - (r : ℕ) : ℕ) : ℝ) * (stdUniformPi n).real (E r) := by
    rw [Finset.sum_congr rfl hsymm, Finset.sum_const, hcard, nsmul_eq_mul]
  have hden : ((n - (r : ℕ) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_iff_lt.mpr r.isLt)
  rw [hEr, eq_div_iff hden, mul_comm, ← hsum_eq, hsum]

/-- For monotone nonincreasing thresholds `k` in `[0, 1]`, the round-`r` false-negative
probability is `k r ^ n / n` (Eq. (4)). -/
theorem measureReal_falseNegAt_eq {n : ℕ} [NeZero n] {k : Fin n → ℝ}
    (hk_anti : Antitone k) (hk_mem : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1) (r : Fin n) :
    (stdUniformPi n).real {x | falseNegAt k r x} = k r ^ n / n := by
  let F : Fin n → Set (Fin n → ℝ) := fun j ↦ {x | x j < k r ∧ x j = sampleMax x}
  have hFm : ∀ j : Fin n, MeasurableSet (F j) := fun j ↦
    (measurableSet_lt (measurable_pi_apply j) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_sampleMax)
  have hFr : (stdUniformPi n).real {x | falseNegAt k r x} = (stdUniformPi n).real (F r) := by
    refine measureReal_congr ?_
    filter_upwards [ae_injective_stdUniformPi n] with x hx
    rw [Set.mem_ofPred_eq, falseNegAt_def, continueBefore_def]
    refine ⟨fun h ↦ h.2, fun ⟨hlt, hmax⟩ ↦ ⟨fun i hi ↦ ?_, hlt, hmax⟩⟩
    have hki : k r ≤ k i := hk_anti (Fin.le_of_lt hi)
    have hxi_le : x i ≤ x r := by rw [hmax]; exact le_sampleMax x i
    exact ⟨lt_of_le_of_lt hxi_le (lt_of_lt_of_le hlt hki),
      fun hEq ↦ (Fin.ne_of_lt hi) (hx (hEq.trans hmax.symm))⟩
  have hsymm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (stdUniformPi n).real (F j) = (stdUniformPi n).real (F r) := by
    intro j _
    let σ : Equiv.Perm (Fin n) := Equiv.swap r j
    have hpre : (fun x : Fin n → ℝ ↦ x ∘ σ) ⁻¹' F r = F j := by
      ext x
      simp [F, σ, sampleMax_comp_perm]
    have hmp := stdUniformPi_measurePreserving_perm σ
    rw [← hpre, Measure.real, Measure.real, hmp.measure_preimage (hFm r).nullMeasurableSet]
  have hcover : (⋃ j ∈ (Finset.univ : Finset (Fin n)), F j) =
      {x : Fin n → ℝ | sampleMax x < k r} := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, exists_true_left, F]
    constructor
    · rintro ⟨j, hlt, hmax⟩
      rwa [← hmax]
    · intro hlt
      obtain ⟨j, hj⟩ := exists_eq_sampleMax x
      exact ⟨j, by rwa [hj], hj⟩
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      i ≠ j → stdUniformPi n (F i ∩ F j) = 0 := by
    intro i _ j _ hij
    refine measure_mono_null (t := {x : Fin n → ℝ | ¬Function.Injective x}) ?_ ?_
    · rintro x ⟨⟨-, hi⟩, ⟨-, hj⟩⟩ hinj
      exact hij (hinj (hi.trans hj.symm))
    · simpa [ae_iff] using ae_injective_stdUniformPi n
  have hsum : ∑ j : Fin n, (stdUniformPi n).real (F j) =
      (stdUniformPi n).real {x : Fin n → ℝ | sampleMax x < k r} := by
    rw [← hcover, measureReal_iUnion_ae_disjoint _ Finset.univ F (fun j _ ↦ hFm j) hdisj]
  have hsum_eq : ∑ j : Fin n, (stdUniformPi n).real (F j) =
      (n : ℝ) * (stdUniformPi n).real (F r) := by
    rw [Finset.sum_congr rfl hsymm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hmax_prob := measureReal_sampleMax_lt_stdUniformPi (m := m) (hk_mem r).1 (hk_mem r).2
  have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [hFr, eq_div_iff hn_ne, mul_comm, ← hsum_eq, hsum, hmax_prob]

end Papers.arxiv_1805_11556
