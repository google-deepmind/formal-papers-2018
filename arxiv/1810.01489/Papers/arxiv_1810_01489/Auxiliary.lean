module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Liu, Jan Vondrak, "Submodular
   Optimization in the MapReduce Model", arXiv:1810.01489, https://arxiv.org/abs/1810.01489.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Moments.Azuma

/-!
# Auxiliary Concentration Inequalities (Section 4)

This module formalizes the two auxiliary concentration inequalities stated in Section 4 of
Liu and Vondrak, *Submodular Optimization in the MapReduce Model* (`arXiv:1810.01489`):

1. **Chernoff bound** (`thm:chernoff`): upper tail bound for a sum of independent
   `[0, 1]`-valued random variables on a general probability space.
2. **Azuma's inequality** (`thm:azuma`): lower tail bound for a submartingale with bounded
   one-step increments on a general filtered probability space.

## Main results

* `Papers.arxiv_1810_01489.chernoff_upper_tail`: Theorem `thm:chernoff` (`main.tex:437-444`).
* `Papers.arxiv_1810_01489.azuma_submartingale_lower_tail`: Theorem `thm:azuma`
  (`main.tex:446-452`).

## References

* Paul Liu and Jan Vondrak, *Submodular Optimization in the MapReduce Model*, SOSA 2019 /
  `arXiv:1810.01489`, Section 4.
-/

public section

namespace Papers.arxiv_1810_01489

open MeasureTheory ProbabilityTheory Real

/-! ## Chernoff bound (`thm:chernoff`) -/

private theorem exp_mul_le_one_add_mul_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (t * s) ≤ 1 + s * (Real.exp t - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.mpr hs.2) hs.1
    (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm s t] at h
  linarith

private theorem mgf_le_exp_mean_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hbound : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf Y P t ≤ Real.exp ((∫ ω, Y ω ∂P) * (Real.exp t - 1)) := by
  have hYint : Integrable Y P := Integrable.of_mem_Icc 0 1 hY.aemeasurable hbound
  have hexp_int : Integrable (fun ω => Real.exp (t * Y ω)) P :=
    integrable_exp_mul_of_mem_Icc hY.aemeasurable hbound
  have hlin_int : Integrable (fun ω => 1 + Y ω * (Real.exp t - 1)) P :=
    (integrable_const 1).add (hYint.mul_const (Real.exp t - 1))
  have hle : ∫ ω, Real.exp (t * Y ω) ∂P ≤ ∫ ω, (1 + Y ω * (Real.exp t - 1)) ∂P :=
    integral_mono_ae hexp_int hlin_int
      (hbound.mono fun ω hω => exp_mul_le_one_add_mul_of_mem_Icc hω t)
  rw [integral_add (integrable_const 1) (hYint.mul_const (Real.exp t - 1)),
    integral_const, probReal_univ, one_smul, integral_mul_const] at hle
  exact hle.trans (by linarith [Real.add_one_le_exp ((∫ ω, Y ω ∂P) * (Real.exp t - 1))])

/-- **Chernoff bound** (`main.tex:437-444`, Theorem `thm:chernoff`):
Let `X_1, …, X_n` be independent random variables taking values in `[0, 1]` almost surely,
let `X = ∑ i, X i`, and let `μ = 𝔼[X]`. Then for any `ε > 0`,
`Pr[X ≥ (1 + ε) μ] ≤ exp (-min(ε, ε²) μ / 3)`. -/
theorem chernoff_upper_tail {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | (1 + ε) * (∫ ω', ∑ i, X i ω' ∂P) ≤ ∑ i, X i ω} ≤
      Real.exp (-(min ε (ε ^ 2) * (∫ ω', ∑ i, X i ω' ∂P) / 3)) := by
  have hXint : ∀ i, Integrable (X i) P := fun i =>
    Integrable.of_mem_Icc 0 1 (hmeas i).aemeasurable (hbound i)
  set μ : ℝ := ∫ ω', ∑ i, X i ω' ∂P
  have hμ_eq : μ = ∑ i, ∫ ω', X i ω' ∂P :=
    integral_finsetSum Finset.univ (fun i _ => hXint i)
  have hμ_nonneg : 0 ≤ μ := by
    rw [hμ_eq]
    refine Finset.sum_nonneg fun i _ => integral_nonneg_of_ae ?_
    exact (hbound i).mono fun ω hω => hω.1
  have hsum_eq : (fun ω => ∑ i, X i ω) = ∑ i ∈ Finset.univ, X i := by
    ext ω
    simp
  have hsum_bound : ∀ᵐ ω ∂P, (∑ i, X i ω) ∈ Set.Icc (0 : ℝ) (Fintype.card ι : ℝ) := by
    have hall : ∀ᵐ ω ∂P, ∀ i : ι, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hbound
    filter_upwards [hall] with ω hω
    refine ⟨Finset.sum_nonneg fun i _ => (hω i).1, ?_⟩
    calc ∑ i, X i ω ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hω i).2
      _ = Fintype.card ι := by simp
  have hsum_meas : Measurable (fun ω => ∑ i, X i ω) :=
    Finset.measurable_sum Finset.univ (fun i _ => hmeas i)
  set t : ℝ := Real.log (1 + ε)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hint_exp : Integrable (fun ω => Real.exp (t * ∑ i, X i ω)) P :=
    integrable_exp_mul_of_mem_Icc hsum_meas.aemeasurable hsum_bound
  have hmarkov : P.real {ω | (1 + ε) * μ ≤ ∑ i, X i ω} ≤
      Real.exp (-t * ((1 + ε) * μ)) * mgf (fun ω => ∑ i, X i ω) P t :=
    measure_ge_le_exp_mul_mgf ((1 + ε) * μ) ht hint_exp
  have hmgf : mgf (fun ω => ∑ i, X i ω) P t ≤ Real.exp (μ * (Real.exp t - 1)) := by
    rw [hsum_eq, hindep.mgf_sum hmeas, hμ_eq, Finset.sum_mul,
      Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => mgf_nonneg)
      (fun i _ => mgf_le_exp_mean_of_mem_Icc (hmeas i) (hbound i) t)
  have h1 : P.real {ω | (1 + ε) * μ ≤ ∑ i, X i ω} ≤
      Real.exp (μ * (ε - (1 + ε) * Real.log (1 + ε))) := by
    refine hmarkov.trans ?_
    refine (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, show Real.exp t = 1 + ε from Real.exp_log (by linarith)]
    refine Real.exp_le_exp.mpr ?_
    dsimp only [t]
    linarith
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hlog : 2 * ε / (ε + 2) ≤ Real.log (1 + ε) := Real.le_log_one_add_of_nonneg hε.le
  have h2 : μ * (ε - (1 + ε) * Real.log (1 + ε)) ≤ -(ε ^ 2 * μ / (2 + ε)) := by
    calc μ * (ε - (1 + ε) * Real.log (1 + ε))
        ≤ μ * (ε - (1 + ε) * (2 * ε / (ε + 2))) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left
            (mul_le_mul_of_nonneg_left hlog (by linarith)) ε) hμ_nonneg
      _ = -(ε ^ 2 * μ / (2 + ε)) := by
          have hpos : (0 : ℝ) < 2 + ε := by linarith
          field_simp
          ring
  refine h2.trans ?_
  rw [neg_le_neg_iff]
  rcases le_or_gt ε 1 with hε1 | hε1
  · rw [min_eq_right (by nlinarith : ε ^ 2 ≤ ε)]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  · rw [min_eq_left (by nlinarith : ε ≤ ε ^ 2)]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have hεμ : 0 ≤ ε * μ := mul_nonneg hε.le hμ_nonneg
    nlinarith

/-! ## Azuma's inequality for submartingales (`thm:azuma`) -/

private theorem condExp_exp_mul_le_of_condExp_nonpos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Z : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hZ : AEMeasurable Z P)
    (hbound : ∀ᵐ ω ∂P, |Z ω| ≤ c) (hmean : P[Z | m] ≤ᵐ[P] 0) {s : ℝ} (hs : 0 ≤ s) :
    P[fun ω => Real.exp (s * Z ω) | m] ≤ᵐ[P] fun _ => Real.exp (c ^ 2 * s ^ 2 / 2) := by
  have hIcc : ∀ᵐ ω ∂P, Z ω ∈ Set.Icc (-c) c := hbound.mono fun ω hω => abs_le.mp hω
  have hZint : Integrable Z P := Integrable.of_mem_Icc (-c) c hZ hIcc
  have hint : Integrable (fun ω => Real.exp (s * Z ω)) P :=
    integrable_exp_mul_of_mem_Icc hZ hIcc
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hZ0 : ∀ᵐ ω ∂P, Real.exp (s * Z ω) = 1 := by
      filter_upwards [hbound] with ω hω
      have : Z ω = 0 := abs_nonpos_iff.mp hω
      simp [this]
    refine (condExp_congr_ae hZ0).trans_le ?_
    rw [condExp_const hm]
    exact Filter.Eventually.of_forall fun _ => by simp
  · have hab : -c < c := by linarith
    set A : ℝ := (c * Real.exp (s * (-c)) - (-c) * Real.exp (s * c)) / (c - (-c))
    set B : ℝ := (Real.exp (s * c) - Real.exp (s * (-c))) / (c - (-c))
    have hB_nonneg : 0 ≤ B := div_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (by linarith)
    have hint2 : Integrable (fun ω => A + B * Z ω) P :=
      (integrable_const A).add (hZint.const_mul B)
    have h1 := condExp_mono (m := m) hint hint2
      (hIcc.mono fun ω hω => Real.exp_mul_le_add_mul hab hω s)
    have h2 := condExp_add (m := m) (integrable_const A) (hZint.const_mul B)
    have h3 := condExp_smul (m := m) (μ := P) B Z
    rw [condExp_const hm] at h2
    have hchord : A ≤ Real.exp (c ^ 2 * s ^ 2 / 2) := by
      have h := TauCeti.Probability.chord_le_exp (a := -c) (b := c) (by linarith) hc_pos.le hab s
      have hnorm : ((‖c - (-c)‖₊ : ℝ) / 2) ^ 2 = c ^ 2 := by
        simp only [coe_nnNorm, Real.norm_eq_abs, sub_neg_eq_add]
        rw [abs_of_pos (by linarith : 0 < c + c)]
        ring
      rw [hnorm] at h
      exact h
    filter_upwards [h1, h2, h3, hmean] with ω h1ω h2ω h3ω h4ω
    have h3ω' : P[fun x => B * Z x | m] ω = B * P[Z | m] ω := h3ω
    have h4ω' : P[Z | m] ω ≤ 0 := h4ω
    have hmul : B * P[Z | m] ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB_nonneg h4ω'
    have h2ω' : P[fun ω => A + B * Z ω | m] ω = A + B * P[Z | m] ω := by
      refine h2ω.trans ?_
      rw [Pi.add_apply, h3ω']
    calc P[fun ω => Real.exp (s * Z ω) | m] ω
        ≤ P[fun ω => A + B * Z ω | m] ω := h1ω
      _ = A + B * P[Z | m] ω := h2ω'
      _ ≤ A := by linarith
      _ ≤ Real.exp (c ^ 2 * s ^ 2 / 2) := hchord

private theorem integral_exp_submartingale_neg_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} (hsub : Submartingale X ℱ P) (n : ℕ)
    (hdiff : ∀ i < n, ∀ᵐ ω ∂P, |X i ω - X (i + 1) ω| ≤ c i) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω => Real.exp (s * (X 0 ω - X n ω))) P ∧
      ∫ ω, Real.exp (s * (X 0 ω - X n ω)) ∂P ≤
        Real.exp (s ^ 2 * (∑ i ∈ Finset.range n, c i ^ 2) / 2) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp
    · simp
  | succ n ih =>
    obtain ⟨hSint, hSmgf⟩ := ih (fun i hi => hdiff i (Nat.lt_succ_of_lt hi))
    have hdn : ∀ᵐ ω ∂P, |X n ω - X (n + 1) ω| ≤ c n := hdiff n (Nat.lt_succ_self n)
    have hcn : 0 ≤ c n := by
      obtain ⟨ω, hω⟩ := hdn.exists
      exact (abs_nonneg _).trans hω
    let S : Ω → ℝ := fun ω => X 0 ω - X n ω
    let Z : Ω → ℝ := fun ω => X n ω - X (n + 1) ω
    have hSm : AEStronglyMeasurable[ℱ n] S P :=
      (((hsub.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le n))).sub
        (hsub.stronglyAdapted n)).aestronglyMeasurable
    have hZm : AEMeasurable Z P :=
      (((hsub.stronglyAdapted n).mono (ℱ.le n)).sub
        ((hsub.stronglyAdapted (n + 1)).mono (ℱ.le (n + 1)))).measurable.aemeasurable
    have hIcc : ∀ᵐ ω ∂P, Z ω ∈ Set.Icc (-c n) (c n) :=
      hdn.mono fun ω hω => abs_le.mp hω
    have hWint : Integrable (fun ω => Real.exp (s * Z ω)) P :=
      integrable_exp_mul_of_mem_Icc hZm hIcc
    have hExpSm : AEStronglyMeasurable[ℱ n] (fun ω => Real.exp (s * S ω)) P :=
      Real.continuous_exp.comp_aestronglyMeasurable (hSm.const_mul s)
    have hZWint : Integrable (fun ω => Real.exp (s * S ω) * Real.exp (s * Z ω)) P := by
      refine hSint.mul_bdd (c := Real.exp (s * c n))
        (hZm.const_mul s).exp.aestronglyMeasurable ?_
      filter_upwards [hdn] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hs
    have hsplit : (fun ω => Real.exp (s * (X 0 ω - X (n + 1) ω))) =
        fun ω => Real.exp (s * S ω) * Real.exp (s * Z ω) := by
      ext ω
      rw [← Real.exp_add]
      congr 1
      dsimp only [S, Z]
      ring
    have hcond_nonpos : P[Z | ℱ n] ≤ᵐ[P] 0 := by
      have h1 : P[Z | ℱ n] =ᵐ[P] P[X n | ℱ n] - P[X (n + 1) | ℱ n] :=
        condExp_sub (hsub.integrable n) (hsub.integrable (n + 1)) (ℱ n)
      have h2 : P[X n | ℱ n] =ᵐ[P] X n := Filter.EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (ℱ.le n) (hsub.stronglyAdapted n) (hsub.integrable n))
      have h3 : X n ≤ᵐ[P] P[X (n + 1) | ℱ n] := hsub.ae_le_condExp (Nat.le_succ n)
      filter_upwards [h1, h2, h3] with ω h1ω h2ω h3ω
      rw [h1ω, Pi.sub_apply, h2ω]
      exact sub_nonpos.mpr h3ω
    have hcond_exp := condExp_exp_mul_le_of_condExp_nonpos (mΩ := mΩ) (ℱ.le n) hcn hZm hdn
      hcond_nonpos hs
    refine ⟨hsplit ▸ hZWint, ?_⟩
    rw [hsplit]
    calc ∫ ω, Real.exp (s * S ω) * Real.exp (s * Z ω) ∂P
        ≤ Real.exp (c n ^ 2 * s ^ 2 / 2) * ∫ ω, Real.exp (s * S ω) ∂P :=
          TauCeti.MeasureTheory.integral_mul_le_of_condExp_le (ℱ.le n) hExpSm
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hSint hWint hZWint
            hcond_exp
      _ ≤ Real.exp (c n ^ 2 * s ^ 2 / 2) *
            Real.exp (s ^ 2 * (∑ i ∈ Finset.range n, c i ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hSmgf (Real.exp_pos _).le
      _ = Real.exp (s ^ 2 * (∑ i ∈ Finset.range (n + 1), c i ^ 2) / 2) := by
          rw [← Real.exp_add, Finset.sum_range_succ]
          congr 1
          ring

/-- **Azuma's inequality for submartingales** (`main.tex:446-452`, Theorem `thm:azuma`):
If `X` is a submartingale with respect to filtration `ℱ` and `|X i - X (i + 1)| ≤ c i`
almost surely for all `i < n`, then for any `t ≥ 0`,
`Pr[X n - X 0 ≤ -t] ≤ exp (-t² / (2 ∑_{i < n} c_i²))`. -/
theorem azuma_submartingale_lower_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} (hsub : Submartingale X ℱ P) (n : ℕ)
    (hdiff : ∀ i < n, ∀ᵐ ω ∂P, |X i ω - X (i + 1) ω| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | X n ω - X 0 ω ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i ∈ Finset.range n, c i ^ 2)) := by
  set V : ℝ := ∑ i ∈ Finset.range n, c i ^ 2
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg (c i)
  rcases hV0.eq_or_lt with hV_zero | hV_pos
  · rw [← hV_zero, mul_zero, div_zero, Real.exp_zero, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · set s : ℝ := t / V
    have hs : 0 ≤ s := div_nonneg ht hV_pos.le
    obtain ⟨hint, hmgf⟩ := integral_exp_submartingale_neg_le hsub n hdiff hs
    have hset : {ω | X n ω - X 0 ω ≤ -t} = {ω | t ≤ X 0 ω - X n ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rw [hset]
    have hmarkov : P.real {ω | t ≤ X 0 ω - X n ω} ≤
        Real.exp (-s * t) * mgf (fun ω => X 0 ω - X n ω) P s :=
      measure_ge_le_exp_mul_mgf t hs hint
    refine hmarkov.trans ?_
    refine (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    change -s * t + s ^ 2 * V / 2 ≤ -t ^ 2 / (2 * V)
    dsimp only [s]
    field_simp [hV_pos.ne']
    linarith

end Papers.arxiv_1810_01489
