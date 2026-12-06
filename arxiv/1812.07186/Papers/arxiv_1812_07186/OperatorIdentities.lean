module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amritam Das, Sachin Shivakumar, Siep
   Weiland, Matthew Peet, "Representation and Stability Analysis of PDE-ODE Coupled Systems",
   arXiv:1812.07186, https://arxiv.org/abs/1812.07186. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_07186.OperatorAlgebra
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Operator Composition and Adjoint Identities on `ℝ^m × L₂^n[a, b]`

Proves the two fundamental operator-algebra identities for bounded partial integral operators
`piOp hab K : CoupledState a b m n →L[ℝ] CoupledState a b m n`:

- Lemma 4 (`piOp_comp`, Eqs. (16)–(17)):
  `(piOp hab K₁).comp (piOp hab K₂) = piOp hab (piCompose a b K₁ K₂)`.
- Lemma 5 (`inner_piOp_eq` and `inner_piOp_left_eq`, Eqs. (20)–(21)):
  `⟪u, piOp hab K v⟫_ℝ = ⟪piOp hab (piAdjoint K) u, v⟫_ℝ` and
  `⟪piOp hab K u, v⟫_ℝ = ⟪u, piOp hab (piAdjoint K) v⟫_ℝ`.

## Main declarations

- `piOp_eq_of_eqOn`: extensionality of `piOp hab K` from kernel agreement on `[a, b]`.
- `inner_piOp_eq`, `inner_piOp_left_eq`: Hilbert-space adjoint identities (Lemma 5).
- `piOp_selfAdjoint_symmetric`: symmetry of `piOp hab K` under self-adjointness of `K`.
- `piOp_comp`: operator composition identity (Lemma 4).

## Source correspondence

- Lemma 4 (Eqs. (16)–(17), Appendix C): composition of two PI operators.
- Lemma 5 (Eqs. (20)–(21), Appendix D): adjoint of a PI operator on
  `ℝ^m × L₂^n([a, b])`.
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix

public section

/-- Two parameter tuples that agree on `P`, on `Icc a b` for `Q₁, Q₂, S`, and on
`Icc a b ×ˢ Icc a b` for `R₁, R₂` induce the same bounded operator `piOp hab`. -/
theorem piOp_eq_of_eqOn {a b : ℝ} (hab : a ≤ b) {m n : ℕ} {K₁ K₂ : PIParams a b m n}
    (hP : K₁.P = K₂.P) (hQ1 : EqOn K₁.Q1 K₂.Q1 (Icc a b))
    (hQ2 : EqOn K₁.Q2 K₂.Q2 (Icc a b)) (hS : EqOn K₁.S K₂.S (Icc a b))
    (hR1 : ∀ s ∈ Icc a b, ∀ η ∈ Icc a b, K₁.R1 s η = K₂.R1 s η)
    (hR2 : ∀ s ∈ Icc a b, ∀ η ∈ Icc a b, K₁.R2 s η = K₂.R2 s η) :
    piOp hab K₁ = piOp hab K₂ := by
  refine ContinuousLinearMap.ext fun u ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp only [piOp_apply_fst, piEvalFst_def, hP]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab] at hs
    rw [hQ1 hs]
  · rw [Lp.ext_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc, piOp_apply_snd_ae hab K₁ u,
      piOp_apply_snd_ae hab K₂ u] with s hs h1 h2
    rw [h1, h2, piEvalSnd_def, piEvalSnd_def, hQ2 hs, hS hs]
    congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [uIcc_of_le hs.1] at hη
      rw [hR1 s hs η ⟨hη.1, hη.2.trans hs.2⟩]
    · refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [uIcc_of_le hs.2] at hη
      rw [hR2 s hs η ⟨hs.1.trans hη.1, hη.2⟩]

private noncomputable def toEuclideanCLM' (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] (StateVec q →L[ℝ] StateVec p) where
  toFun M := M.toEuclideanLin.toContinuousLinearMap
  map_add' M₁ M₂ :=
    ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2
      (Matrix.add_mulVec M₁ M₂ (WithLp.ofLp x))
  map_smul' c M :=
    ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2
      (Matrix.smul_mulVec c M (WithLp.ofLp x))

private lemma continuous_toEuclideanCLM' {p q : ℕ} :
    Continuous (fun M : Matrix (Fin p) (Fin q) ℝ ↦ M.toEuclideanLin.toContinuousLinearMap) :=
  (toEuclideanCLM' p q).continuous_of_finiteDimensional

private lemma integrableOn_matVec_1d {a b : ℝ} {p q : ℕ}
    {F : ℝ → Matrix (Fin p) (Fin q) ℝ} (hF : ContinuousOn F (Icc a b)) (z : L2State a b q) :
    IntegrableOn (fun s ↦ (F s).toEuclideanLin (z s)) (Icc a b) := by
  have hF_op : ContinuousOn (fun s ↦ (F s).toEuclideanLin.toContinuousLinearMap) (Icc a b) :=
    continuous_toEuclideanCLM'.comp_continuousOn hF
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_op
  set C₀ := max C 0
  have hz_int : IntegrableOn (⇑z) (Icc a b) := (Lp.memLp z).integrable one_le_two
  refine (hz_int.norm.const_mul C₀).mono' ?_ ?_
  · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hF_op.aestronglyMeasurable measurableSet_Icc).prodMk (Lp.aestronglyMeasurable z))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hle : ‖(F s).toEuclideanLin.toContinuousLinearMap‖ ≤ C₀ :=
      (hC s hs).trans (le_max_left C 0)
    calc ‖(F s).toEuclideanLin (z s)‖
        ≤ ‖(F s).toEuclideanLin.toContinuousLinearMap‖ * ‖z s‖ :=
          ((F s).toEuclideanLin.toContinuousLinearMap).le_opNorm (z s)
      _ ≤ C₀ * ‖z s‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma intervalIntegrable_matVec_sub {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    {p q : ℕ} {F : ℝ → Matrix (Fin p) (Fin q) ℝ} (hF : ContinuousOn F (Icc a b))
    (z : L2State a b q) :
    IntervalIntegrable (fun s ↦ (F s).toEuclideanLin (z s)) volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
  exact (integrableOn_matVec_1d hF z).mono_set
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc hau hvb))

private lemma intervalIntegrable_matVec_2d_left {a b s u v : ℝ} (hs : s ∈ Icc a b)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) {p q : ℕ}
    {K : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b)) (z : L2State a b q) :
    IntervalIntegrable (fun η ↦ (K s η).toEuclideanLin (z η)) volume u v :=
  intervalIntegrable_matVec_sub hau huv hvb
    (hK.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hη ↦ ⟨hs, hη⟩)) z

private lemma integrableOn_inner_matVec_1d {a b : ℝ} {p q : ℕ}
    {F : ℝ → Matrix (Fin p) (Fin q) ℝ} (hF : ContinuousOn F (Icc a b))
    (z₁ : L2State a b p) (z₂ : L2State a b q) :
    IntegrableOn (fun s ↦ ⟪z₁ s, (F s).toEuclideanLin (z₂ s)⟫_ℝ) (Icc a b) := by
  have hF_op : ContinuousOn (fun s ↦ (F s).toEuclideanLin.toContinuousLinearMap) (Icc a b) :=
    continuous_toEuclideanCLM'.comp_continuousOn hF
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_op
  set C₀ := max C 0
  set μ := volume.restrict (Icc a b)
  have h1 : MemLp (fun s ↦ ‖z₁ s‖) 2 μ := (Lp.memLp z₁).norm
  have h2 : MemLp (fun s ↦ C₀ * ‖z₂ s‖) 2 μ := ((Lp.memLp z₂).norm).const_mul C₀
  refine (h1.integrable_mul h2).mono' ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun s ↦ (F s).toEuclideanLin (z₂ s)) μ :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hF_op.aestronglyMeasurable measurableSet_Icc).prodMk (Lp.aestronglyMeasurable z₂))
    exact continuous_inner.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable z₁).prodMk hmeas)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hle : ‖(F s).toEuclideanLin.toContinuousLinearMap‖ ≤ C₀ :=
      (hC s hs).trans (le_max_left C 0)
    calc ‖⟪z₁ s, (F s).toEuclideanLin (z₂ s)⟫_ℝ‖
        ≤ ‖z₁ s‖ * ‖(F s).toEuclideanLin (z₂ s)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z₁ s‖ * (‖(F s).toEuclideanLin.toContinuousLinearMap‖ * ‖z₂ s‖) :=
          mul_le_mul_of_nonneg_left
            (((F s).toEuclideanLin.toContinuousLinearMap).le_opNorm (z₂ s)) (norm_nonneg _)
      _ ≤ ‖z₁ s‖ * (C₀ * ‖z₂ s‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (norm_nonneg _)

private lemma integrableOn_inner_matVec_2d {a b : ℝ} {p q : ℕ}
    {K : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b))
    (z₁ : L2State a b p) (z₂ : L2State a b q) :
    IntegrableOn (Function.uncurry fun s η ↦ ⟪z₁ s, (K s η).toEuclideanLin (z₂ η)⟫_ℝ)
      (Icc a b ×ˢ Icc a b) := by
  have hK_op : ContinuousOn
      (fun x : ℝ × ℝ ↦ (K x.1 x.2).toEuclideanLin.toContinuousLinearMap) (Icc a b ×ˢ Icc a b) :=
    continuous_toEuclideanCLM'.comp_continuousOn hK
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_op
  set C₀ := max C 0
  set μ := volume.restrict (Icc a b)
  have h1 : MemLp (fun x : ℝ × ℝ ↦ ‖z₁ x.1‖) 2 (μ.prod μ) :=
    MeasureTheory.MemLp.comp_fst ((Lp.memLp z₁).norm) μ
  have h2 : MemLp (fun x : ℝ × ℝ ↦ C₀ * ‖z₂ x.2‖) 2 (μ.prod μ) :=
    MeasureTheory.MemLp.comp_snd (((Lp.memLp z₂).norm).const_mul C₀) μ
  have hprod : IntegrableOn (fun x : ℝ × ℝ ↦ ‖z₁ x.1‖ * (C₀ * ‖z₂ x.2‖))
      (Icc a b ×ˢ Icc a b) := by
    rw [IntegrableOn, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
    exact h1.integrable_mul h2
  refine hprod.mono' ?_ ?_
  · have hz2 : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ z₂ x.2)
        (volume.restrict (Icc a b ×ˢ Icc a b)) := by
      rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
      exact MeasureTheory.AEStronglyMeasurable.comp_snd (Lp.aestronglyMeasurable z₂)
    have hmeas2 : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ (K x.1 x.2).toEuclideanLin (z₂ x.2))
        (volume.restrict (Icc a b ×ˢ Icc a b)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hK_op.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).prodMk hz2)
    have hz1 : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ z₁ x.1)
        (volume.restrict (Icc a b ×ˢ Icc a b)) := by
      rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
      exact MeasureTheory.AEStronglyMeasurable.comp_fst (Lp.aestronglyMeasurable z₁)
    exact continuous_inner.comp_aestronglyMeasurable (hz1.prodMk hmeas2)
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
    have hle : ‖(K x.1 x.2).toEuclideanLin.toContinuousLinearMap‖ ≤ C₀ :=
      (hC x hx).trans (le_max_left C 0)
    calc ‖Function.uncurry (fun s η ↦ ⟪z₁ s, (K s η).toEuclideanLin (z₂ η)⟫_ℝ) x‖
        ≤ ‖z₁ x.1‖ * ‖(K x.1 x.2).toEuclideanLin (z₂ x.2)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z₁ x.1‖ * (‖(K x.1 x.2).toEuclideanLin.toContinuousLinearMap‖ * ‖z₂ x.2‖) :=
          mul_le_mul_of_nonneg_left
            (((K x.1 x.2).toEuclideanLin.toContinuousLinearMap).le_opNorm (z₂ x.2))
            (norm_nonneg _)
      _ ≤ ‖z₁ x.1‖ * (C₀ * ‖z₂ x.2‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (norm_nonneg _)

private lemma ioc_ae_eq_ioo' (u s : ℝ) : (Ioc u s : Set ℝ) =ᵐ[volume] Ioo u s := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton s)
    simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hx
    rcases hx.2 with h1 | h2
    · exact absurd hx.1.1 (not_lt.mpr h1)
    · exact le_antisymm hx.1.2 h2
  · rw [Set.sdiff_eq_empty.mpr Ioo_subset_Ioc_self]
    simp

private lemma aestronglyMeasurable_lower_kernel_integral {a b : ℝ} {p q : ℕ}
    {K : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b)) (z : L2State a b q) :
    AEStronglyMeasurable (fun s ↦ ∫ η in a..s, (K s η).toEuclideanLin (z η))
      (volume.restrict (Ioc a b)) := by
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  let Ψ : ℝ × ℝ → StateVec p := S.indicator (fun x ↦ (K x.1 x.2).toEuclideanLin (z x.2))
  have hΨ_int : Integrable Ψ ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact ((integrableOn_uncurry_matVec_Icc hK z).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator hS_meas
  refine (MeasureTheory.AEStronglyMeasurable.integral_prod_right' hΨ_int.aestronglyMeasurable).congr
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [intervalIntegral.integral_of_le hs.1.le,
    MeasureTheory.setIntegral_congr_set (ioc_ae_eq_ioo' a s),
    ← MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1 with η
  by_cases hη : η ∈ Ioo a s
  · have hη_ab : η ∈ Ioc a b := ⟨hη.1, hη.2.le.trans hs.2⟩
    simp [Ψ, S, indicator_of_mem hη, indicator_of_mem hη_ab,
      indicator_of_mem (show (s, η) ∈ S from hη.2)]
  · simp only [mem_Ioo, not_and_or, not_lt] at hη
    rcases hη with hle | hge
    · rw [indicator_of_notMem (fun h : η ∈ Ioo a s ↦ not_lt.mpr hle h.1),
        indicator_of_notMem (fun h : η ∈ Ioc a b ↦ not_lt.mpr hle h.1)]
    · dsimp only [Ψ]
      rw [indicator_of_notMem (fun h : η ∈ Ioo a s ↦ not_lt.mpr hge h.2)]
      by_cases hη_ab : η ∈ Ioc a b
      · rw [indicator_of_mem hη_ab,
          indicator_of_notMem (show (s, η) ∉ S by simp [S]; linarith)]
      · rw [indicator_of_notMem hη_ab]

private lemma aestronglyMeasurable_upper_kernel_integral {a b : ℝ} {p q : ℕ}
    {K : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b)) (z : L2State a b q) :
    AEStronglyMeasurable (fun s ↦ ∫ η in s..b, (K s η).toEuclideanLin (z η))
      (volume.restrict (Ioc a b)) := by
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  let Ψ : ℝ × ℝ → StateVec p := S.indicator (fun x ↦ (K x.1 x.2).toEuclideanLin (z x.2))
  have hΨ_int : Integrable Ψ ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact ((integrableOn_uncurry_matVec_Icc hK z).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator hS_meas
  refine (MeasureTheory.AEStronglyMeasurable.integral_prod_right' hΨ_int.aestronglyMeasurable).congr
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [intervalIntegral.integral_of_le hs.2,
    ← MeasureTheory.integral_indicator measurableSet_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1 with η
  by_cases hη : η ∈ Ioc s b
  · have hη_ab : η ∈ Ioc a b := ⟨hs.1.trans hη.1, hη.2⟩
    simp [Ψ, S, indicator_of_mem hη, indicator_of_mem hη_ab,
      indicator_of_mem (show (s, η) ∈ S from hη.1)]
  · simp only [mem_Ioc, not_and_or, not_lt, not_le] at hη
    rcases hη with hle | hgt
    · dsimp only [Ψ]
      rw [indicator_of_notMem (fun h : η ∈ Ioc s b ↦ not_lt.mpr hle h.1)]
      by_cases hη_ab : η ∈ Ioc a b
      · rw [indicator_of_mem hη_ab,
          indicator_of_notMem (show (s, η) ∉ S by simp [S]; linarith)]
      · rw [indicator_of_notMem hη_ab]
    · rw [indicator_of_notMem (fun h : η ∈ Ioc s b ↦ not_le.mpr hgt h.2),
        indicator_of_notMem (fun h : η ∈ Ioc a b ↦ not_le.mpr hgt h.2)]

private lemma real_inner_intervalIntegral_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a b : ℝ} (x : E) {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) :
    ⟪x, ∫ s in a..b, f s⟫_ℝ = ∫ s in a..b, ⟪x, f s⟫_ℝ :=
  ((innerSL ℝ x).intervalIntegral_comp_comm hf).symm

private lemma real_inner_intervalIntegral_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a b : ℝ} {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) (x : E) :
    ⟪∫ s in a..b, f s, x⟫_ℝ = ∫ s in a..b, ⟪f s, x⟫_ℝ := by
  rw [real_inner_comm, real_inner_intervalIntegral_right x hf]
  simp_rw [real_inner_comm]

private lemma inner_toEuclideanLin_transpose {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : StateVec p) (y : StateVec q) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply]
  ring

private lemma l2State_inner_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    (z₁ z₂ : L2State a b n) :
    ⟪z₁, z₂⟫_ℝ = ∫ s in a..b, ⟪z₁ s, z₂ s⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm]

private lemma inner_l2_matVec_const_right {a b : ℝ} (hab : a ≤ b) {m n : ℕ}
    {F : ℝ → Matrix (Fin n) (Fin m) ℝ} (hF : ContinuousOn F (Icc a b))
    (z : L2State a b n) (x : StateVec m) :
    (∫ s in a..b, ⟪z s, (F s).toEuclideanLin x⟫_ℝ) =
      ⟪∫ s in a..b, (F s)ᵀ.toEuclideanLin (z s), x⟫_ℝ := by
  have hFt : ContinuousOn (fun s ↦ (F s)ᵀ) (Icc a b) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply_apply j i).comp_continuousOn hF
  have hint : IntervalIntegrable (fun s ↦ (F s)ᵀ.toEuclideanLin (z s)) volume a b :=
    intervalIntegrable_matVec_sub le_rfl hab le_rfl hFt z
  simp_rw [inner_toEuclideanLin_transpose]
  exact (real_inner_intervalIntegral_left hint x).symm

private lemma inner_l2_kernel_lower_adj {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {K : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b))
    (z₁ z₂ : L2State a b n) :
    (∫ s in a..b, ⟪z₁ s, ∫ η in a..s, (K s η).toEuclideanLin (z₂ η)⟫_ℝ) =
      ∫ s in a..b, ⟪∫ η in s..b, (K η s)ᵀ.toEuclideanLin (z₁ η), z₂ s⟫_ℝ := by
  have heq1 : (∫ s in a..b, ⟪z₁ s, ∫ η in a..s, (K s η).toEuclideanLin (z₂ η)⟫_ℝ) =
      ∫ s in a..b, ∫ η in a..s, ⟪z₁ s, (K s η).toEuclideanLin (z₂ η)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab] at hs
    exact real_inner_intervalIntegral_right (z₁ s)
      (intervalIntegrable_matVec_2d_left hs le_rfl hs.1 hs.2 hK z₂)
  rw [heq1, intervalIntegral_swap_le hab (integrableOn_inner_matVec_2d hK z₁ z₂)]
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  rw [uIcc_of_le hab] at hη
  have hKt : ContinuousOn (Function.uncurry fun η' s' ↦ (K s' η')ᵀ) (Icc a b ×ˢ Icc a b) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply_apply j i).comp_continuousOn
        (hK.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩))
  have hint : IntervalIntegrable (fun s ↦ (K s η)ᵀ.toEuclideanLin (z₁ s)) volume η b :=
    intervalIntegrable_matVec_2d_left hη hη.1 hη.2 le_rfl hKt z₁
  simp_rw [inner_toEuclideanLin_transpose]
  exact (real_inner_intervalIntegral_left hint (z₂ η)).symm

private lemma inner_l2_kernel_upper_adj {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {K : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b))
    (z₁ z₂ : L2State a b n) :
    (∫ s in a..b, ⟪z₁ s, ∫ η in s..b, (K s η).toEuclideanLin (z₂ η)⟫_ℝ) =
      ∫ s in a..b, ⟪∫ η in a..s, (K η s)ᵀ.toEuclideanLin (z₁ η), z₂ s⟫_ℝ := by
  have heq1 : (∫ s in a..b, ⟪z₁ s, ∫ η in s..b, (K s η).toEuclideanLin (z₂ η)⟫_ℝ) =
      ∫ s in a..b, ∫ η in s..b, ⟪z₁ s, (K s η).toEuclideanLin (z₂ η)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab] at hs
    exact real_inner_intervalIntegral_right (z₁ s)
      (intervalIntegrable_matVec_2d_left hs hs.1 hs.2 le_rfl hK z₂)
  have hK' : ContinuousOn (Function.uncurry fun η s ↦ (K s η)ᵀ) (Icc a b ×ˢ Icc a b) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply_apply j i).comp_continuousOn
        (hK.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩))
  have hswap : (∫ η in a..b, ∫ s in a..η, ⟪z₂ η, (K s η)ᵀ.toEuclideanLin (z₁ s)⟫_ℝ) =
      ∫ s in a..b, ∫ η in s..b, ⟪z₂ η, (K s η)ᵀ.toEuclideanLin (z₁ s)⟫_ℝ :=
    intervalIntegral_swap_le hab (integrableOn_inner_matVec_2d hK' z₂ z₁)
  have hpt : ∀ s η, ⟪z₁ s, (K s η).toEuclideanLin (z₂ η)⟫_ℝ =
      ⟪z₂ η, (K s η)ᵀ.toEuclideanLin (z₁ s)⟫_ℝ := by
    intro s η
    rw [inner_toEuclideanLin_transpose, real_inner_comm]
  simp_rw [hpt] at heq1
  rw [heq1, ← hswap]
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  rw [uIcc_of_le hab] at hη
  have hint : IntervalIntegrable (fun s ↦ (K s η)ᵀ.toEuclideanLin (z₁ s)) volume a η :=
    intervalIntegrable_matVec_2d_left hη le_rfl hη.1 hη.2 hK' z₁
  rw [← real_inner_intervalIntegral_right (z₂ η) hint, real_inner_comm]

private lemma intervalIntegrable_inner_kernel_lower {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {K : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b))
    (z₁ z₂ : L2State a b n) :
    IntervalIntegrable
      (fun s ↦ ⟪z₁ s, ∫ η in a..s, (K s η).toEuclideanLin (z₂ η)⟫_ℝ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hK_op : ContinuousOn
      (fun x : ℝ × ℝ ↦ (K x.1 x.2).toEuclideanLin.toContinuousLinearMap) (Icc a b ×ˢ Icc a b) :=
    continuous_toEuclideanCLM'.comp_continuousOn hK
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_op
  set M₀ := max M 0
  set C := M₀ * ∫ η in Icc a b, ‖z₂ η‖
  have hdom : IntegrableOn (fun s ↦ C * ‖z₁ s‖) (Icc a b) :=
    ((Lp.memLp z₁).integrable one_le_two).norm.const_mul C
  refine (hdom.mono_set Ioc_subset_Icc_self).mono' ?_ ?_
  · exact continuous_inner.comp_aestronglyMeasurable
      (((Lp.aestronglyMeasurable z₁).mono_set Ioc_subset_Icc_self).prodMk
        (aestronglyMeasurable_lower_kernel_integral hK z₂))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_icc : s ∈ Icc a b := Ioc_subset_Icc_self hs
    have hz_int : IntegrableOn (fun η ↦ M₀ * ‖z₂ η‖) (Icc a b) :=
      ((Lp.memLp z₂).integrable one_le_two).norm.const_mul M₀
    have hbound : ‖∫ η in a..s, (K s η).toEuclideanLin (z₂ η)‖ ≤ C := by
      calc ‖∫ η in a..s, (K s η).toEuclideanLin (z₂ η)‖
          ≤ ∫ η in a..s, ‖(K s η).toEuclideanLin (z₂ η)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs_icc.1
        _ ≤ ∫ η in a..s, M₀ * ‖z₂ η‖ := by
            refine intervalIntegral.integral_mono_on hs_icc.1 ?_ ?_ fun η hη ↦ ?_
            · exact (intervalIntegrable_matVec_2d_left hs_icc le_rfl hs_icc.1 hs_icc.2 hK z₂).norm
            · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs_icc.1]
              exact hz_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs_icc.2))
            · have hle : ‖(K s η).toEuclideanLin.toContinuousLinearMap‖ ≤ M₀ :=
                (hM (s, η) ⟨hs_icc, ⟨hη.1, hη.2.trans hs_icc.2⟩⟩).trans (le_max_left M 0)
              calc ‖(K s η).toEuclideanLin (z₂ η)‖
                  ≤ ‖(K s η).toEuclideanLin.toContinuousLinearMap‖ * ‖z₂ η‖ :=
                    ((K s η).toEuclideanLin.toContinuousLinearMap).le_opNorm (z₂ η)
                _ ≤ M₀ * ‖z₂ η‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = ∫ η in Ioc a s, M₀ * ‖z₂ η‖ := intervalIntegral.integral_of_le hs_icc.1
        _ ≤ ∫ η in Icc a b, M₀ * ‖z₂ η‖ :=
            MeasureTheory.setIntegral_mono_set hz_int
              (Eventually.of_forall fun _ ↦ mul_nonneg (le_max_right M 0) (norm_nonneg _))
              (Eventually.of_forall fun _ hη ↦ ⟨hη.1.le, hη.2.trans hs_icc.2⟩)
        _ = C := MeasureTheory.integral_const_mul M₀ (fun η ↦ ‖z₂ η‖)
    calc ‖⟪z₁ s, ∫ η in a..s, (K s η).toEuclideanLin (z₂ η)⟫_ℝ‖
        ≤ ‖z₁ s‖ * ‖∫ η in a..s, (K s η).toEuclideanLin (z₂ η)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z₁ s‖ * C := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ = C * ‖z₁ s‖ := mul_comm _ _

private lemma intervalIntegrable_inner_kernel_upper {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {K : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b))
    (z₁ z₂ : L2State a b n) :
    IntervalIntegrable
      (fun s ↦ ⟪z₁ s, ∫ η in s..b, (K s η).toEuclideanLin (z₂ η)⟫_ℝ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hK_op : ContinuousOn
      (fun x : ℝ × ℝ ↦ (K x.1 x.2).toEuclideanLin.toContinuousLinearMap) (Icc a b ×ˢ Icc a b) :=
    continuous_toEuclideanCLM'.comp_continuousOn hK
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_op
  set M₀ := max M 0
  set C := M₀ * ∫ η in Icc a b, ‖z₂ η‖
  have hdom : IntegrableOn (fun s ↦ C * ‖z₁ s‖) (Icc a b) :=
    ((Lp.memLp z₁).integrable one_le_two).norm.const_mul C
  refine (hdom.mono_set Ioc_subset_Icc_self).mono' ?_ ?_
  · exact continuous_inner.comp_aestronglyMeasurable
      (((Lp.aestronglyMeasurable z₁).mono_set Ioc_subset_Icc_self).prodMk
        (aestronglyMeasurable_upper_kernel_integral hK z₂))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_icc : s ∈ Icc a b := Ioc_subset_Icc_self hs
    have hz_int : IntegrableOn (fun η ↦ M₀ * ‖z₂ η‖) (Icc a b) :=
      ((Lp.memLp z₂).integrable one_le_two).norm.const_mul M₀
    have hbound : ‖∫ η in s..b, (K s η).toEuclideanLin (z₂ η)‖ ≤ C := by
      calc ‖∫ η in s..b, (K s η).toEuclideanLin (z₂ η)‖
          ≤ ∫ η in s..b, ‖(K s η).toEuclideanLin (z₂ η)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs_icc.2
        _ ≤ ∫ η in s..b, M₀ * ‖z₂ η‖ := by
            refine intervalIntegral.integral_mono_on hs_icc.2 ?_ ?_ fun η hη ↦ ?_
            · exact (intervalIntegrable_matVec_2d_left hs_icc hs_icc.1 hs_icc.2 le_rfl hK z₂).norm
            · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs_icc.2]
              exact hz_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs_icc.1))
            · have hle : ‖(K s η).toEuclideanLin.toContinuousLinearMap‖ ≤ M₀ :=
                (hM (s, η) ⟨hs_icc, ⟨hs_icc.1.trans hη.1, hη.2⟩⟩).trans (le_max_left M 0)
              calc ‖(K s η).toEuclideanLin (z₂ η)‖
                  ≤ ‖(K s η).toEuclideanLin.toContinuousLinearMap‖ * ‖z₂ η‖ :=
                    ((K s η).toEuclideanLin.toContinuousLinearMap).le_opNorm (z₂ η)
                _ ≤ M₀ * ‖z₂ η‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = ∫ η in Ioc s b, M₀ * ‖z₂ η‖ := intervalIntegral.integral_of_le hs_icc.2
        _ ≤ ∫ η in Icc a b, M₀ * ‖z₂ η‖ :=
            MeasureTheory.setIntegral_mono_set hz_int
              (Eventually.of_forall fun _ ↦ mul_nonneg (le_max_right M 0) (norm_nonneg _))
              (Eventually.of_forall fun _ hη ↦ ⟨hs_icc.1.trans hη.1.le, hη.2⟩)
        _ = C := MeasureTheory.integral_const_mul M₀ (fun η ↦ ‖z₂ η‖)
    calc ‖⟪z₁ s, ∫ η in s..b, (K s η).toEuclideanLin (z₂ η)⟫_ℝ‖
        ≤ ‖z₁ s‖ * ‖∫ η in s..b, (K s η).toEuclideanLin (z₂ η)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z₁ s‖ * C := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ = C * ‖z₁ s‖ := mul_comm _ _

/-- Hilbert-space adjoint identity `⟪u, 𝒫_K v⟫ = ⟪𝒫_{K*} u, v⟫` on `ℝ^m × L₂^n([a, b])`
(Lemma 5, Eqs. (20)–(21)). -/
theorem inner_piOp_eq {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K : PIParams a b m n)
    (u v : CoupledState a b m n) :
    ⟪u, piOp hab K v⟫_ℝ = ⟪piOp hab (piAdjoint K) u, v⟫_ℝ := by
  set x₁ := (WithLp.ofLp u).1
  set z₁ := (WithLp.ofLp u).2
  set x₂ := (WithLp.ofLp v).1
  set z₂ := (WithLp.ofLp v).2
  have hlhs_snd : ⟪z₁, (WithLp.ofLp (piOp hab K v)).2⟫_ℝ =
      ∫ s in a..b, ⟪z₁ s, piEvalSnd a b K x₂ z₂ s⟫_ℝ := by
    rw [l2State_inner_eq_intervalIntegral hab, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have hae := piOp_apply_snd_ae hab K v
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hae
    filter_upwards [hae] with s hs_ae hs_ioc
    rw [hs_ae (Ioc_subset_Icc_self hs_ioc)]
  have hrhs_snd : ⟪(WithLp.ofLp (piOp hab (piAdjoint K) u)).2, z₂⟫_ℝ =
      ∫ s in a..b, ⟪piEvalSnd a b (piAdjoint K) x₁ z₁ s, z₂ s⟫_ℝ := by
    rw [l2State_inner_eq_intervalIntegral hab, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have hae := piOp_apply_snd_ae hab (piAdjoint K) u
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hae
    filter_upwards [hae] with s hs_ae hs_ioc
    rw [hs_ae (Ioc_subset_Icc_self hs_ioc)]
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    piOp_apply_fst, piOp_apply_fst, hlhs_snd, hrhs_snd]
  have hQ1_int : IntervalIntegrable (fun s ↦ (K.Q1 s).toEuclideanLin (z₂ s)) volume a b :=
    intervalIntegrable_matVec_sub le_rfl hab le_rfl K.continuousOn_Q1 z₂
  have hQ2adj_int : IntervalIntegrable (fun s ↦ ((K.Q2 s)ᵀ).toEuclideanLin (z₁ s)) volume a b :=
    intervalIntegrable_matVec_sub le_rfl hab le_rfl (piAdjoint K).continuousOn_Q1 z₁
  have hlhs_fst : ⟪x₁, piEvalFst a b K x₂ z₂⟫_ℝ =
      ⟪x₁, K.P.toEuclideanLin x₂⟫_ℝ + ∫ s in a..b, ⟪x₁, (K.Q1 s).toEuclideanLin (z₂ s)⟫_ℝ := by
    rw [piEvalFst_def, inner_add_right, real_inner_intervalIntegral_right x₁ hQ1_int]
  have hrhs_fst : ⟪piEvalFst a b (piAdjoint K) x₁ z₁, x₂⟫_ℝ =
      ⟪K.Pᵀ.toEuclideanLin x₁, x₂⟫_ℝ +
        ⟪∫ s in a..b, ((K.Q2 s)ᵀ).toEuclideanLin (z₁ s), x₂⟫_ℝ := by
    rw [piEvalFst_def, inner_add_left, piAdjoint_P]
    congr 1
  have hL_q2 : IntervalIntegrable (fun s ↦ ⟪z₁ s, (K.Q2 s).toEuclideanLin x₂⟫_ℝ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hcont : ContinuousOn (fun s ↦ (K.Q2 s).toEuclideanLin x₂) (Icc a b) :=
      ContinuousOn.clm_apply
        (continuous_toEuclideanCLM'.comp_continuousOn K.continuousOn_Q2) continuousOn_const
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    set C₀ := max C 0
    have hdom : IntegrableOn (fun s ↦ C₀ * ‖z₁ s‖) (Icc a b) :=
      ((Lp.memLp z₁).integrable one_le_two).norm.const_mul C₀
    refine (hdom.mono_set Ioc_subset_Icc_self).mono' ?_ ?_
    · exact (continuous_inner.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable z₁).prodMk
          (hcont.aestronglyMeasurable measurableSet_Icc))).mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      calc ‖⟪z₁ s, (K.Q2 s).toEuclideanLin x₂⟫_ℝ‖
          ≤ ‖z₁ s‖ * ‖(K.Q2 s).toEuclideanLin x₂‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖z₁ s‖ * C₀ :=
            mul_le_mul_of_nonneg_left ((hC s (Ioc_subset_Icc_self hs)).trans (le_max_left C 0))
              (norm_nonneg _)
        _ = C₀ * ‖z₁ s‖ := mul_comm _ _
  have hL_s : IntervalIntegrable (fun s ↦ ⟪z₁ s, (K.S s).toEuclideanLin (z₂ s)⟫_ℝ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (integrableOn_inner_matVec_1d K.continuousOn_S z₁ z₂).mono_set Ioc_subset_Icc_self
  have hL_r1 := intervalIntegrable_inner_kernel_lower hab K.continuousOn_R1 z₁ z₂
  have hL_r2 := intervalIntegrable_inner_kernel_upper hab K.continuousOn_R2 z₁ z₂
  have hR_q2 : IntervalIntegrable
      (fun s ↦ ⟪((piAdjoint K).Q2 s).toEuclideanLin x₁, z₂ s⟫_ℝ) volume a b := by
    have hpt : ∀ s, ⟪((piAdjoint K).Q2 s).toEuclideanLin x₁, z₂ s⟫_ℝ =
        ⟪z₂ s, ((piAdjoint K).Q2 s).toEuclideanLin x₁⟫_ℝ := fun s ↦ real_inner_comm _ _
    simp_rw [hpt]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hcont : ContinuousOn (fun s ↦ ((piAdjoint K).Q2 s).toEuclideanLin x₁) (Icc a b) :=
      ContinuousOn.clm_apply
        (continuous_toEuclideanCLM'.comp_continuousOn (piAdjoint K).continuousOn_Q2)
        continuousOn_const
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    set C₀ := max C 0
    have hdom : IntegrableOn (fun s ↦ C₀ * ‖z₂ s‖) (Icc a b) :=
      ((Lp.memLp z₂).integrable one_le_two).norm.const_mul C₀
    refine (hdom.mono_set Ioc_subset_Icc_self).mono' ?_ ?_
    · exact (continuous_inner.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable z₂).prodMk
          (hcont.aestronglyMeasurable measurableSet_Icc))).mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      calc ‖⟪z₂ s, ((piAdjoint K).Q2 s).toEuclideanLin x₁⟫_ℝ‖
          ≤ ‖z₂ s‖ * ‖((piAdjoint K).Q2 s).toEuclideanLin x₁‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖z₂ s‖ * C₀ :=
            mul_le_mul_of_nonneg_left ((hC s (Ioc_subset_Icc_self hs)).trans (le_max_left C 0))
              (norm_nonneg _)
        _ = C₀ * ‖z₂ s‖ := mul_comm _ _
  have hR_s : IntervalIntegrable
      (fun s ↦ ⟪((piAdjoint K).S s).toEuclideanLin (z₁ s), z₂ s⟫_ℝ) volume a b := by
    have hpt : ∀ s, ⟪((piAdjoint K).S s).toEuclideanLin (z₁ s), z₂ s⟫_ℝ =
        ⟪z₂ s, ((piAdjoint K).S s).toEuclideanLin (z₁ s)⟫_ℝ := fun s ↦ real_inner_comm _ _
    simp_rw [hpt]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (integrableOn_inner_matVec_1d (piAdjoint K).continuousOn_S z₂ z₁).mono_set
      Ioc_subset_Icc_self
  have hR_r1 : IntervalIntegrable
      (fun s ↦ ⟪∫ η in a..s, ((piAdjoint K).R1 s η).toEuclideanLin (z₁ η), z₂ s⟫_ℝ) volume a b := by
    have hpt : ∀ s, ⟪∫ η in a..s, ((piAdjoint K).R1 s η).toEuclideanLin (z₁ η), z₂ s⟫_ℝ =
        ⟪z₂ s, ∫ η in a..s, ((piAdjoint K).R1 s η).toEuclideanLin (z₁ η)⟫_ℝ :=
      fun s ↦ real_inner_comm _ _
    simp_rw [hpt]
    exact intervalIntegrable_inner_kernel_lower hab (piAdjoint K).continuousOn_R1 z₂ z₁
  have hR_r2 : IntervalIntegrable
      (fun s ↦ ⟪∫ η in s..b, ((piAdjoint K).R2 s η).toEuclideanLin (z₁ η), z₂ s⟫_ℝ) volume a b := by
    have hpt : ∀ s, ⟪∫ η in s..b, ((piAdjoint K).R2 s η).toEuclideanLin (z₁ η), z₂ s⟫_ℝ =
        ⟪z₂ s, ∫ η in s..b, ((piAdjoint K).R2 s η).toEuclideanLin (z₁ η)⟫_ℝ :=
      fun s ↦ real_inner_comm _ _
    simp_rw [hpt]
    exact intervalIntegrable_inner_kernel_upper hab (piAdjoint K).continuousOn_R2 z₂ z₁
  have hlhs_snd_exp : (∫ s in a..b, ⟪z₁ s, piEvalSnd a b K x₂ z₂ s⟫_ℝ) =
      (∫ s in a..b, ⟪z₁ s, (K.Q2 s).toEuclideanLin x₂⟫_ℝ) +
      (∫ s in a..b, ⟪z₁ s, (K.S s).toEuclideanLin (z₂ s)⟫_ℝ) +
      (∫ s in a..b, ⟪z₁ s, ∫ η in a..s, (K.R1 s η).toEuclideanLin (z₂ η)⟫_ℝ) +
      (∫ s in a..b, ⟪z₁ s, ∫ η in s..b, (K.R2 s η).toEuclideanLin (z₂ η)⟫_ℝ) := by
    simp_rw [piEvalSnd_def, inner_add_right]
    rw [intervalIntegral.integral_add ((hL_q2.add hL_s).add hL_r1) hL_r2,
      intervalIntegral.integral_add (hL_q2.add hL_s) hL_r1,
      intervalIntegral.integral_add hL_q2 hL_s]
  have hrhs_snd_exp : (∫ s in a..b, ⟪piEvalSnd a b (piAdjoint K) x₁ z₁ s, z₂ s⟫_ℝ) =
      (∫ s in a..b, ⟪((piAdjoint K).Q2 s).toEuclideanLin x₁, z₂ s⟫_ℝ) +
      (∫ s in a..b, ⟪((piAdjoint K).S s).toEuclideanLin (z₁ s), z₂ s⟫_ℝ) +
      (∫ s in a..b, ⟪∫ η in a..s, ((piAdjoint K).R1 s η).toEuclideanLin (z₁ η), z₂ s⟫_ℝ) +
      (∫ s in a..b, ⟪∫ η in s..b, ((piAdjoint K).R2 s η).toEuclideanLin (z₁ η), z₂ s⟫_ℝ) := by
    simp_rw [piEvalSnd_def, inner_add_left]
    rw [intervalIntegral.integral_add ((hR_q2.add hR_s).add hR_r1) hR_r2,
      intervalIntegral.integral_add (hR_q2.add hR_s) hR_r1,
      intervalIntegral.integral_add hR_q2 hR_s]
  rw [hlhs_fst, hrhs_fst, hlhs_snd_exp, hrhs_snd_exp]
  have ht1 : ⟪x₁, K.P.toEuclideanLin x₂⟫_ℝ = ⟪K.Pᵀ.toEuclideanLin x₁, x₂⟫_ℝ :=
    inner_toEuclideanLin_transpose K.P x₁ x₂
  have ht2 : (∫ s in a..b, ⟪x₁, (K.Q1 s).toEuclideanLin (z₂ s)⟫_ℝ) =
      ∫ s in a..b, ⟪((piAdjoint K).Q2 s).toEuclideanLin x₁, z₂ s⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [piAdjoint_Q2, inner_toEuclideanLin_transpose]
  have ht3 : (∫ s in a..b, ⟪z₁ s, (K.Q2 s).toEuclideanLin x₂⟫_ℝ) =
      ⟪∫ s in a..b, ((K.Q2 s)ᵀ).toEuclideanLin (z₁ s), x₂⟫_ℝ :=
    inner_l2_matVec_const_right hab K.continuousOn_Q2 z₁ x₂
  have ht4 : (∫ s in a..b, ⟪z₁ s, (K.S s).toEuclideanLin (z₂ s)⟫_ℝ) =
      ∫ s in a..b, ⟪((piAdjoint K).S s).toEuclideanLin (z₁ s), z₂ s⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [piAdjoint_S, inner_toEuclideanLin_transpose]
  have ht5 : (∫ s in a..b, ⟪z₁ s, ∫ η in a..s, (K.R1 s η).toEuclideanLin (z₂ η)⟫_ℝ) =
      ∫ s in a..b, ⟪∫ η in s..b, ((piAdjoint K).R2 s η).toEuclideanLin (z₁ η), z₂ s⟫_ℝ := by
    simpa only [piAdjoint_R2] using inner_l2_kernel_lower_adj hab K.continuousOn_R1 z₁ z₂
  have ht6 : (∫ s in a..b, ⟪z₁ s, ∫ η in s..b, (K.R2 s η).toEuclideanLin (z₂ η)⟫_ℝ) =
      ∫ s in a..b, ⟪∫ η in a..s, ((piAdjoint K).R1 s η).toEuclideanLin (z₁ η), z₂ s⟫_ℝ := by
    simpa only [piAdjoint_R1] using inner_l2_kernel_upper_adj hab K.continuousOn_R2 z₁ z₂
  rw [ht1, ht2, ht3, ht4, ht5, ht6]
  ring

/-- Left-hand Hilbert-space adjoint identity `⟪𝒫_K u, v⟫ = ⟪u, 𝒫_{K*} v⟫` on
`ℝ^m × L₂^n([a, b])` (Lemma 5, Eqs. (20)–(21)). -/
theorem inner_piOp_left_eq {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K : PIParams a b m n)
    (u v : CoupledState a b m n) :
    ⟪piOp hab K u, v⟫_ℝ = ⟪u, piOp hab (piAdjoint K) v⟫_ℝ := by
  rw [real_inner_comm, inner_piOp_eq hab K v u, real_inner_comm]

/-- If `K` is self-adjoint (`Pᵀ = P`, `Q₂ = Q₁ᵀ`, `Sᵀ = S`, `R₂(s, η) = R₁(η, s)ᵀ`), then
`piOp hab K` is symmetric on `CoupledState a b m n`. -/
theorem piOp_selfAdjoint_symmetric {a b : ℝ} (hab : a ≤ b) {m n : ℕ} {K : PIParams a b m n}
    (hP : K.Pᵀ = K.P) (hQ : ∀ s ∈ Icc a b, K.Q2 s = (K.Q1 s)ᵀ)
    (hS : ∀ s ∈ Icc a b, (K.S s)ᵀ = K.S s)
    (hR : ∀ s ∈ Icc a b, ∀ η ∈ Icc a b, K.R2 s η = (K.R1 η s)ᵀ)
    (u v : CoupledState a b m n) :
    ⟪u, piOp hab K v⟫_ℝ = ⟪piOp hab K u, v⟫_ℝ := by
  have hadj : piOp hab (piAdjoint K) = piOp hab K := by
    refine piOp_eq_of_eqOn hab hP (fun s hs ↦ ?_) (fun s hs ↦ ?_) hS
      (fun s hs η hη ↦ ?_) (fun s hs η hη ↦ ?_)
    · simp [piAdjoint_Q1, hQ s hs]
    · simp [piAdjoint_Q2, hQ s hs]
    · simp [piAdjoint_R1, hR η hη s hs]
    · simp [piAdjoint_R2, hR s hs η hη]
  rw [inner_piOp_eq hab K u v, hadj]

end

end Papers.arxiv_1812_07186
