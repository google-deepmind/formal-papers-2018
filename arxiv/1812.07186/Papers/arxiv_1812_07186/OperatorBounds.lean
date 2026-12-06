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

public import Papers.arxiv_1812_07186.Defs
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bounded Linear Partial Integral Operators on `ℝ^m × L₂^n[a, b]`

Constructs the continuous linear operator
`piOp hab K : CoupledState a b m n →L[ℝ] CoupledState a b m n` associated with a kernel parameter
tuple `K : PIParams a b m n`, and proves its componentwise evaluation and linearity lemmas
(`piOp_add`, `piOp_smul`, `piOp_neg`, `piOp_sub`).

## Main declarations

- `piOp`: bounded linear PI operator `\mathcal{P}_{\{P, Q_1, Q_2, S, R_1, R_2\}}` on
  `CoupledState a b m n`.
- `piOp_apply_fst`, `piOp_apply_snd_ae`: finite-dimensional and spatial evaluation identities.
- `piOp_add`, `piOp_smul`, `piOp_neg`, `piOp_sub`: linearity in the parameter tuple.

## Source correspondence

- Definition 2 (Eq. (14)): operator `\mathcal{P}_{\{P, Q_1, Q_2, S, R_1, R_2\}}` on
  `\mathbb{R}^{n_{\text{o}}} \times L_2^{n_{\text{p}}}[a, b]`.
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

private noncomputable def toEuclideanCLMLin (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] (StateVec q →L[ℝ] StateVec p) where
  toFun M := M.toEuclideanLin.toContinuousLinearMap
  map_add' M₁ M₂ :=
    ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2
      (Matrix.add_mulVec M₁ M₂ (WithLp.ofLp x))
  map_smul' c M :=
    ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2
      (Matrix.smul_mulVec c M (WithLp.ofLp x))

private lemma continuous_toEuclideanCLM {p q : ℕ} :
    Continuous (fun M : Matrix (Fin p) (Fin q) ℝ ↦ M.toEuclideanLin.toContinuousLinearMap) :=
  (toEuclideanCLMLin p q).continuous_of_finiteDimensional

private lemma exists_norm_bound_Icc {a b : ℝ} {p q : ℕ}
    {F : ℝ → Matrix (Fin p) (Fin q) ℝ} (hF : ContinuousOn F (Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc a b, ‖(F s).toEuclideanLin.toContinuousLinearMap‖ ≤ M := by
  have hcont : ContinuousOn (fun s ↦ ‖(F s).toEuclideanLin.toContinuousLinearMap‖) (Icc a b) :=
    (continuous_norm.comp continuous_toEuclideanCLM).comp_continuousOn hF
  rcases isCompact_Icc.bddAbove_image hcont with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right C 0, fun s hs ↦ ?_⟩
  have hle : ‖(F s).toEuclideanLin.toContinuousLinearMap‖ ≤ C := hC ⟨s, hs, rfl⟩
  exact le_trans hle (le_max_left C 0)

private lemma exists_norm_bound_Icc_prod {a b : ℝ} {p q : ℕ}
    {F : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc a b, ∀ η ∈ Icc a b,
      ‖(F s η).toEuclideanLin.toContinuousLinearMap‖ ≤ M := by
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ ‖(F p.1 p.2).toEuclideanLin.toContinuousLinearMap‖)
      (Icc a b ×ˢ Icc a b) :=
    (continuous_norm.comp continuous_toEuclideanCLM).comp_continuousOn hF
  rcases (isCompact_Icc.prod isCompact_Icc).bddAbove_image hcont with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right C 0, fun s hs η hη ↦ ?_⟩
  have hle : ‖(F s η).toEuclideanLin.toContinuousLinearMap‖ ≤ C := hC ⟨(s, η), ⟨hs, hη⟩, rfl⟩
  exact le_trans hle (le_max_left C 0)

private lemma l2State_integrable {a b : ℝ} {n : ℕ} (z : L2State a b n) :
    Integrable (⇑z) (volume.restrict (Icc a b)) :=
  (Lp.memLp z).integrable one_le_two

private lemma l2State_setIntegral_norm_le {a b : ℝ} (hab : a ≤ b) {n : ℕ} (z : L2State a b n) :
    ∫ s in Icc a b, ‖z s‖ ≤ Real.sqrt (b - a) * ‖z‖ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [Measure.restrict_singleton]
  set μ := volume.restrict (Icc a b)
  have h1 : ∫ s, ‖z s‖ ∂μ ≤
      (∫ s, ‖z s‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    have hpq : (2 : ℝ).HolderConjugate 2 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hz2 : MemLp (fun s ↦ ‖z s‖) (ENNReal.ofReal 2) μ := by
      simpa using (Lp.memLp z).norm
    simpa only [mul_one] using MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ ↦ zero_le_one)
      hz2 (memLp_const (1 : ℝ))
  have h2 : (∫ s, ‖z s‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖z‖ := by
    have he := (Lp.memLp z).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [Lp.norm_def, he, ENNReal.toReal_ofReal (by positivity)]
    simp [μ]
  have h3 : (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (b - a) := by
    simp [μ, max_eq_left (sub_nonneg.mpr hab), Real.sqrt_eq_rpow]
  rw [h2, h3, mul_comm] at h1
  exact h1

private lemma aestronglyMeasurable_matVec {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℕ} {F : α → Matrix (Fin p) (Fin q) ℝ} {z : α → StateVec q}
    (hF : AEStronglyMeasurable (fun x ↦ (F x).toEuclideanLin.toContinuousLinearMap) μ)
    (hz : AEStronglyMeasurable z μ) :
    AEStronglyMeasurable (fun x ↦ (F x).toEuclideanLin (z x)) μ :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hF.prodMk hz)

private lemma integrableOn_matVec_Icc {a b : ℝ} {p q : ℕ}
    {F : ℝ → Matrix (Fin p) (Fin q) ℝ} (hF : ContinuousOn F (Icc a b))
    (z : L2State a b q) :
    IntegrableOn (fun s ↦ (F s).toEuclideanLin (z s)) (Icc a b) := by
  obtain ⟨M, hM, hMb⟩ := exists_norm_bound_Icc hF
  have hae : AEStronglyMeasurable (fun s ↦ (F s).toEuclideanLin (z s))
      (volume.restrict (Icc a b)) := by
    have hcont : ContinuousOn (fun s ↦ (F s).toEuclideanLin.toContinuousLinearMap) (Icc a b) :=
      continuous_toEuclideanCLM.comp_continuousOn hF
    exact aestronglyMeasurable_matVec (hcont.aestronglyMeasurable measurableSet_Icc)
      (Lp.aestronglyMeasurable z)
  refine Integrable.mono' ((l2State_integrable z).norm.const_mul M) hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  calc ‖(F s).toEuclideanLin (z s)‖
      ≤ ‖(F s).toEuclideanLin.toContinuousLinearMap‖ * ‖z s‖ :=
        (F s).toEuclideanLin.toContinuousLinearMap.le_opNorm (z s)
    _ ≤ M * ‖z s‖ := mul_le_mul_of_nonneg_right (hMb s hs) (norm_nonneg _)

private lemma norm_piEvalFst_le {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K : PIParams a b m n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : StateVec m) (z : L2State a b n),
      ‖piEvalFst a b K x (⇑z)‖ ≤ C * (‖x‖ + ‖z‖) := by
  obtain ⟨MQ, hMQ, hMQb⟩ := exists_norm_bound_Icc K.continuousOn_Q1
  set MP := ‖K.P.toEuclideanLin.toContinuousLinearMap‖
  set C := max MP (MQ * Real.sqrt (b - a))
  refine ⟨C, le_trans (norm_nonneg _) (le_max_left _ _), fun x z ↦ ?_⟩
  rw [piEvalFst_def]
  have hint : ‖∫ s in a..b, (K.Q1 s).toEuclideanLin (z s)‖ ≤
      MQ * Real.sqrt (b - a) * ‖z‖ := by
    rw [intervalIntegral.integral_of_le hab]
    calc ‖∫ s in Ioc a b, (K.Q1 s).toEuclideanLin (z s)‖
        ≤ ∫ s in Ioc a b, ‖(K.Q1 s).toEuclideanLin (z s)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc a b, MQ * ‖z s‖ := by
          refine setIntegral_mono_on
            ((integrableOn_matVec_Icc K.continuousOn_Q1 z).norm.mono_measure
              (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
            (((l2State_integrable z).norm.const_mul MQ).mono_measure
              (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
            measurableSet_Ioc fun s hs ↦ ?_
          exact le_trans ((K.Q1 s).toEuclideanLin.toContinuousLinearMap.le_opNorm (z s))
            (mul_le_mul_of_nonneg_right (hMQb s (Ioc_subset_Icc_self hs)) (norm_nonneg _))
      _ ≤ ∫ s in Icc a b, MQ * ‖z s‖ :=
          setIntegral_mono_set ((l2State_integrable z).norm.const_mul MQ)
            (ae_of_all _ fun _ ↦ mul_nonneg hMQ (norm_nonneg _))
            (ae_of_all _ fun _ h ↦ Ioc_subset_Icc_self h)
      _ = MQ * ∫ s in Icc a b, ‖z s‖ := integral_const_mul MQ _
      _ ≤ MQ * (Real.sqrt (b - a) * ‖z‖) :=
          mul_le_mul_of_nonneg_left (l2State_setIntegral_norm_le hab z) hMQ
      _ = MQ * Real.sqrt (b - a) * ‖z‖ := by ring
  calc ‖K.P.toEuclideanLin x + ∫ s in a..b, (K.Q1 s).toEuclideanLin (z s)‖
      ≤ ‖K.P.toEuclideanLin x‖ + ‖∫ s in a..b, (K.Q1 s).toEuclideanLin (z s)‖ :=
        norm_add_le _ _
    _ ≤ MP * ‖x‖ + MQ * Real.sqrt (b - a) * ‖z‖ :=
        add_le_add (K.P.toEuclideanLin.toContinuousLinearMap.le_opNorm x) hint
    _ ≤ C * ‖x‖ + C * ‖z‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = C * (‖x‖ + ‖z‖) := by ring

private lemma memLp_piEvalSnd {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K : PIParams a b m n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : StateVec m) (z : L2State a b n),
      MemLp (piEvalSnd a b K x (⇑z)) 2 (volume.restrict (Icc a b)) ∧
        (eLpNorm (piEvalSnd a b K x (⇑z)) 2 (volume.restrict (Icc a b))).toReal ≤
          C * (‖x‖ + ‖z‖) := by
  set μ := volume.restrict (Icc a b)
  obtain ⟨MQ2, hMQ2, hMQ2b⟩ := exists_norm_bound_Icc K.continuousOn_Q2
  obtain ⟨MS, hMS, hMSb⟩ := exists_norm_bound_Icc K.continuousOn_S
  obtain ⟨MR1, hMR1, hMR1b⟩ := exists_norm_bound_Icc_prod K.continuousOn_R1
  obtain ⟨MR2, hMR2, hMR2b⟩ := exists_norm_bound_Icc_prod K.continuousOn_R2
  set C1 := MQ2 * Real.sqrt (b - a)
  set C2 := MS + (MR1 + MR2) * (b - a)
  set C := max C1 C2
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun x z ↦ ?_⟩
  have h_term1 : MemLp (fun s ↦ (K.Q2 s).toEuclideanLin x) 2 μ := by
    refine MemLp.of_bound ?_ (MQ2 * ‖x‖) ?_
    · have hcont : ContinuousOn (fun s ↦ (K.Q2 s).toEuclideanLin.toContinuousLinearMap) (Icc a b) :=
        continuous_toEuclideanCLM.comp_continuousOn K.continuousOn_Q2
      exact aestronglyMeasurable_matVec (hcont.aestronglyMeasurable measurableSet_Icc)
        aestronglyMeasurable_const
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact le_trans ((K.Q2 s).toEuclideanLin.toContinuousLinearMap.le_opNorm x)
        (mul_le_mul_of_nonneg_right (hMQ2b s hs) (norm_nonneg _))
  have h_term2 : MemLp (fun s ↦ (K.S s).toEuclideanLin (z s)) 2 μ := by
    have hae : AEStronglyMeasurable (fun s ↦ (K.S s).toEuclideanLin (z s)) μ := by
      have hcont : ContinuousOn (fun s ↦ (K.S s).toEuclideanLin.toContinuousLinearMap) (Icc a b) :=
        continuous_toEuclideanCLM.comp_continuousOn K.continuousOn_S
      exact aestronglyMeasurable_matVec (hcont.aestronglyMeasurable measurableSet_Icc)
        (Lp.aestronglyMeasurable z)
    refine (Lp.memLp z).norm.const_mul MS |>.mono hae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖(K.S s).toEuclideanLin (z s)‖
        ≤ ‖(K.S s).toEuclideanLin.toContinuousLinearMap‖ * ‖z s‖ :=
          (K.S s).toEuclideanLin.toContinuousLinearMap.le_opNorm (z s)
      _ ≤ MS * ‖z s‖ := mul_le_mul_of_nonneg_right (hMSb s hs) (norm_nonneg _)
      _ = ‖MS * ‖z s‖‖ := by rw [Real.norm_of_nonneg (mul_nonneg hMS (norm_nonneg _))]
  have h_int1_eq : ∀ s ∈ Icc a b,
      (∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) =
        ∫ η, Set.indicator (Ioc a s) (fun η ↦ (K.R1 s η).toEuclideanLin (z η)) η ∂μ := by
    intro s hs
    have hsub : Ioc a s ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    rw [intervalIntegral.integral_of_le hs.1, ← integral_indicator measurableSet_Ioc]
    simp only [μ]
    symm
    rw [← integral_indicator measurableSet_Icc, Set.indicator_indicator, inter_eq_right.mpr hsub]
  have h_int2_eq : ∀ s ∈ Icc a b,
      (∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) =
        ∫ η, Set.indicator (Ioc s b) (fun η ↦ (K.R2 s η).toEuclideanLin (z η)) η ∂μ := by
    intro s hs
    have hsub : Ioc s b ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1)
    rw [intervalIntegral.integral_of_le hs.2, ← integral_indicator measurableSet_Ioc]
    simp only [μ]
    symm
    rw [← integral_indicator measurableSet_Icc, Set.indicator_indicator, inter_eq_right.mpr hsub]
  have h_term3 : MemLp (fun s ↦ ∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) 2 μ := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc a p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ ↦ (K.R1 p.1 p.2).toEuclideanLin.toContinuousLinearMap)
        (Icc a b ×ˢ Icc a b) :=
      continuous_toEuclideanCLM.comp_continuousOn K.continuousOn_R1
    have hae_prod : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Set.indicator (Ioc a p.1) (fun η ↦ (K.R1 p.1 η).toEuclideanLin (z η)) p.2)
        (μ.prod μ) := by
      have h1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (K.R1 p.1 p.2).toEuclideanLin.toContinuousLinearMap) (μ.prod μ) := by
        dsimp [μ]
        rw [Measure.prod_restrict]
        exact hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
      exact (aestronglyMeasurable_matVec h1 ((Lp.aestronglyMeasurable z).comp_snd)).indicator hset
    have hae_int : AEStronglyMeasurable
        (fun s ↦ ∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) μ := by
      refine (hae_prod.integral_prod_right').congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (h_int1_eq s hs).symm
    refine MemLp.of_bound hae_int (MR1 * Real.sqrt (b - a) * ‖z‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsub : Ioc a s ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    have hR1s : ContinuousOn (fun η ↦ K.R1 s η) (Icc a b) :=
      K.continuousOn_R1.comp (Continuous.continuousOn (by fun_prop : Continuous fun η : ℝ ↦ (s, η)))
        (fun η hη ↦ ⟨hs, hη⟩)
    rw [intervalIntegral.integral_of_le hs.1]
    calc ‖∫ η in Ioc a s, (K.R1 s η).toEuclideanLin (z η)‖
        ≤ ∫ η in Ioc a s, ‖(K.R1 s η).toEuclideanLin (z η)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ η in Ioc a s, MR1 * ‖z η‖ := by
          refine setIntegral_mono_on
            ((integrableOn_matVec_Icc hR1s z).norm.mono_measure (Measure.restrict_mono hsub le_rfl))
            (((l2State_integrable z).norm.const_mul MR1).mono_measure
              (Measure.restrict_mono hsub le_rfl))
            measurableSet_Ioc fun η hη ↦ ?_
          exact le_trans ((K.R1 s η).toEuclideanLin.toContinuousLinearMap.le_opNorm (z η))
            (mul_le_mul_of_nonneg_right (hMR1b s hs η (hsub hη)) (norm_nonneg _))
      _ ≤ ∫ η in Icc a b, MR1 * ‖z η‖ :=
          setIntegral_mono_set ((l2State_integrable z).norm.const_mul MR1)
            (ae_of_all _ fun _ ↦ mul_nonneg hMR1 (norm_nonneg _))
            (ae_of_all _ fun _ h ↦ hsub h)
      _ = MR1 * ∫ η in Icc a b, ‖z η‖ := integral_const_mul MR1 _
      _ ≤ MR1 * (Real.sqrt (b - a) * ‖z‖) :=
          mul_le_mul_of_nonneg_left (l2State_setIntegral_norm_le hab z) hMR1
      _ = MR1 * Real.sqrt (b - a) * ‖z‖ := by ring
  have h_term4 : MemLp (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) 2 μ := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc p.1 b} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ ↦ (K.R2 p.1 p.2).toEuclideanLin.toContinuousLinearMap)
        (Icc a b ×ˢ Icc a b) :=
      continuous_toEuclideanCLM.comp_continuousOn K.continuousOn_R2
    have hae_prod : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Set.indicator (Ioc p.1 b) (fun η ↦ (K.R2 p.1 η).toEuclideanLin (z η)) p.2)
        (μ.prod μ) := by
      have h1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (K.R2 p.1 p.2).toEuclideanLin.toContinuousLinearMap) (μ.prod μ) := by
        dsimp [μ]
        rw [Measure.prod_restrict]
        exact hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
      exact (aestronglyMeasurable_matVec h1 ((Lp.aestronglyMeasurable z).comp_snd)).indicator hset
    have hae_int : AEStronglyMeasurable
        (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) μ := by
      refine (hae_prod.integral_prod_right').congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (h_int2_eq s hs).symm
    refine MemLp.of_bound hae_int (MR2 * Real.sqrt (b - a) * ‖z‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsub : Ioc s b ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1)
    have hR2s : ContinuousOn (fun η ↦ K.R2 s η) (Icc a b) :=
      K.continuousOn_R2.comp (Continuous.continuousOn (by fun_prop : Continuous fun η : ℝ ↦ (s, η)))
        (fun η hη ↦ ⟨hs, hη⟩)
    rw [intervalIntegral.integral_of_le hs.2]
    calc ‖∫ η in Ioc s b, (K.R2 s η).toEuclideanLin (z η)‖
        ≤ ∫ η in Ioc s b, ‖(K.R2 s η).toEuclideanLin (z η)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ η in Ioc s b, MR2 * ‖z η‖ := by
          refine setIntegral_mono_on
            ((integrableOn_matVec_Icc hR2s z).norm.mono_measure (Measure.restrict_mono hsub le_rfl))
            (((l2State_integrable z).norm.const_mul MR2).mono_measure
              (Measure.restrict_mono hsub le_rfl))
            measurableSet_Ioc fun η hη ↦ ?_
          exact le_trans ((K.R2 s η).toEuclideanLin.toContinuousLinearMap.le_opNorm (z η))
            (mul_le_mul_of_nonneg_right (hMR2b s hs η (hsub hη)) (norm_nonneg _))
      _ ≤ ∫ η in Icc a b, MR2 * ‖z η‖ :=
          setIntegral_mono_set ((l2State_integrable z).norm.const_mul MR2)
            (ae_of_all _ fun _ ↦ mul_nonneg hMR2 (norm_nonneg _))
            (ae_of_all _ fun _ h ↦ hsub h)
      _ = MR2 * ∫ η in Icc a b, ‖z η‖ := integral_const_mul MR2 _
      _ ≤ MR2 * (Real.sqrt (b - a) * ‖z‖) :=
          mul_le_mul_of_nonneg_left (l2State_setIntegral_norm_le hab z) hMR2
      _ = MR2 * Real.sqrt (b - a) * ‖z‖ := by ring
  have hmem : MemLp (piEvalSnd a b K x (⇑z)) 2 μ := by
    have hsum : MemLp (fun s ↦ (K.Q2 s).toEuclideanLin x + (K.S s).toEuclideanLin (z s) +
        (∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) +
        (∫ η in s..b, (K.R2 s η).toEuclideanLin (z η))) 2 μ :=
      ((h_term1.add h_term2).add h_term3).add h_term4
    have hfn : piEvalSnd a b K x (⇑z) =
        (fun s ↦ (K.Q2 s).toEuclideanLin x + (K.S s).toEuclideanLin (z s) +
          (∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) +
          (∫ η in s..b, (K.R2 s η).toEuclideanLin (z η))) :=
      funext (piEvalSnd_def a b K x (⇑z))
    exact hfn ▸ hsum
  refine ⟨hmem, ?_⟩
  have hμ_univ : (μ Set.univ).toReal ^ (1 / (2 : ℝ)) = Real.sqrt (b - a) := by
    simp [μ, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), Real.sqrt_eq_rpow]
  have hn1 : (eLpNorm (fun s ↦ (K.Q2 s).toEuclideanLin x) 2 μ).toReal ≤ C1 * ‖x‖ := by
    have hbound : eLpNorm (fun s ↦ (K.Q2 s).toEuclideanLin x) 2 μ ≤
        μ Set.univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (MQ2 * ‖x‖) := by
      refine eLpNorm_le_of_ae_bound h_term1.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact le_trans ((K.Q2 s).toEuclideanLin.toContinuousLinearMap.le_opNorm x)
        (mul_le_mul_of_nonneg_right (hMQ2b s hs) (norm_nonneg _))
    calc (eLpNorm (fun s ↦ (K.Q2 s).toEuclideanLin x) 2 μ).toReal
        ≤ (μ Set.univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (MQ2 * ‖x‖)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp [μ, Real.volume_Icc]) (by simp)) hbound
      _ = C1 * ‖x‖ := by
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, ← one_div, hμ_univ,
            ENNReal.toReal_ofReal (mul_nonneg hMQ2 (norm_nonneg _))]
          dsimp [C1]; ring
  have hn2 : (eLpNorm (fun s ↦ (K.S s).toEuclideanLin (z s)) 2 μ).toReal ≤ MS * ‖z‖ := by
    have hle : eLpNorm (fun s ↦ (K.S s).toEuclideanLin (z s)) 2 μ ≤
        eLpNorm (fun s ↦ MS * ‖z s‖) 2 μ :=
      eLpNorm_mono_ae h_term2.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        calc ‖(K.S s).toEuclideanLin (z s)‖
            ≤ ‖(K.S s).toEuclideanLin.toContinuousLinearMap‖ * ‖z s‖ :=
              (K.S s).toEuclideanLin.toContinuousLinearMap.le_opNorm (z s)
          _ ≤ MS * ‖z s‖ := mul_le_mul_of_nonneg_right (hMSb s hs) (norm_nonneg _)
          _ = ‖MS * ‖z s‖‖ := (Real.norm_of_nonneg (mul_nonneg hMS (norm_nonneg _))).symm)
    have hnorm_eq : eLpNorm (fun s ↦ ‖z s‖) 2 μ = eLpNorm (⇑z) 2 μ :=
      eLpNorm_norm (f := ⇑z) (Lp.aestronglyMeasurable z)
    calc (eLpNorm (fun s ↦ (K.S s).toEuclideanLin (z s)) 2 μ).toReal
        ≤ (eLpNorm (fun s ↦ MS * ‖z s‖) 2 μ).toReal :=
          ENNReal.toReal_mono ((Lp.memLp z).norm.const_mul MS).eLpNorm_ne_top hle
      _ = MS * ‖z‖ := by
          have hsmul : (fun s ↦ MS * ‖z s‖) = MS • (fun s ↦ ‖z s‖) := rfl
          rw [hsmul, eLpNorm_const_smul, hnorm_eq, ENNReal.toReal_mul,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg hMS, ENNReal.toReal_ofReal hMS, Lp.norm_def]
  have hn3 : (eLpNorm (fun s ↦ ∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) 2 μ).toReal ≤
      MR1 * (b - a) * ‖z‖ := by
    have hbound : eLpNorm (fun s ↦ ∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) 2 μ ≤
        μ Set.univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (MR1 * Real.sqrt (b - a) * ‖z‖) := by
      refine eLpNorm_le_of_ae_bound h_term3.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hsub : Ioc a s ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
      have hR1s : ContinuousOn (fun η ↦ K.R1 s η) (Icc a b) :=
        K.continuousOn_R1.comp
          (Continuous.continuousOn (by fun_prop : Continuous fun η : ℝ ↦ (s, η)))
          (fun η hη ↦ ⟨hs, hη⟩)
      rw [intervalIntegral.integral_of_le hs.1]
      calc ‖∫ η in Ioc a s, (K.R1 s η).toEuclideanLin (z η)‖
          ≤ ∫ η in Ioc a s, ‖(K.R1 s η).toEuclideanLin (z η)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ η in Ioc a s, MR1 * ‖z η‖ := by
            refine setIntegral_mono_on
              ((integrableOn_matVec_Icc hR1s z).norm.mono_measure
                (Measure.restrict_mono hsub le_rfl))
              (((l2State_integrable z).norm.const_mul MR1).mono_measure
                (Measure.restrict_mono hsub le_rfl))
              measurableSet_Ioc fun η hη ↦ ?_
            exact le_trans ((K.R1 s η).toEuclideanLin.toContinuousLinearMap.le_opNorm (z η))
              (mul_le_mul_of_nonneg_right (hMR1b s hs η (hsub hη)) (norm_nonneg _))
        _ ≤ ∫ η in Icc a b, MR1 * ‖z η‖ :=
            setIntegral_mono_set ((l2State_integrable z).norm.const_mul MR1)
              (ae_of_all _ fun _ ↦ mul_nonneg hMR1 (norm_nonneg _))
              (ae_of_all _ fun _ h ↦ hsub h)
        _ = MR1 * ∫ η in Icc a b, ‖z η‖ := integral_const_mul MR1 _
        _ ≤ MR1 * (Real.sqrt (b - a) * ‖z‖) :=
            mul_le_mul_of_nonneg_left (l2State_setIntegral_norm_le hab z) hMR1
        _ = MR1 * Real.sqrt (b - a) * ‖z‖ := by ring
    calc (eLpNorm (fun s ↦ ∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) 2 μ).toReal
        ≤ (μ Set.univ ^ (ENNReal.toReal 2)⁻¹ *
            ENNReal.ofReal (MR1 * Real.sqrt (b - a) * ‖z‖)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp [μ, Real.volume_Icc]) (by simp)) hbound
      _ = MR1 * (Real.sqrt (b - a) * Real.sqrt (b - a)) * ‖z‖ := by
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, ← one_div, hμ_univ,
            ENNReal.toReal_ofReal (by positivity)]
          ring
      _ = MR1 * (b - a) * ‖z‖ := by rw [Real.mul_self_sqrt (sub_nonneg.mpr hab)]
  have hn4 : (eLpNorm (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) 2 μ).toReal ≤
      MR2 * (b - a) * ‖z‖ := by
    have hbound : eLpNorm (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) 2 μ ≤
        μ Set.univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (MR2 * Real.sqrt (b - a) * ‖z‖) := by
      refine eLpNorm_le_of_ae_bound h_term4.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hsub : Ioc s b ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1)
      have hR2s : ContinuousOn (fun η ↦ K.R2 s η) (Icc a b) :=
        K.continuousOn_R2.comp
          (Continuous.continuousOn (by fun_prop : Continuous fun η : ℝ ↦ (s, η)))
          (fun η hη ↦ ⟨hs, hη⟩)
      rw [intervalIntegral.integral_of_le hs.2]
      calc ‖∫ η in Ioc s b, (K.R2 s η).toEuclideanLin (z η)‖
          ≤ ∫ η in Ioc s b, ‖(K.R2 s η).toEuclideanLin (z η)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ η in Ioc s b, MR2 * ‖z η‖ := by
            refine setIntegral_mono_on
              ((integrableOn_matVec_Icc hR2s z).norm.mono_measure
                (Measure.restrict_mono hsub le_rfl))
              (((l2State_integrable z).norm.const_mul MR2).mono_measure
                (Measure.restrict_mono hsub le_rfl))
              measurableSet_Ioc fun η hη ↦ ?_
            exact le_trans ((K.R2 s η).toEuclideanLin.toContinuousLinearMap.le_opNorm (z η))
              (mul_le_mul_of_nonneg_right (hMR2b s hs η (hsub hη)) (norm_nonneg _))
        _ ≤ ∫ η in Icc a b, MR2 * ‖z η‖ :=
            setIntegral_mono_set ((l2State_integrable z).norm.const_mul MR2)
              (ae_of_all _ fun _ ↦ mul_nonneg hMR2 (norm_nonneg _))
              (ae_of_all _ fun _ h ↦ hsub h)
        _ = MR2 * ∫ η in Icc a b, ‖z η‖ := integral_const_mul MR2 _
        _ ≤ MR2 * (Real.sqrt (b - a) * ‖z‖) :=
            mul_le_mul_of_nonneg_left (l2State_setIntegral_norm_le hab z) hMR2
        _ = MR2 * Real.sqrt (b - a) * ‖z‖ := by ring
    calc (eLpNorm (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) 2 μ).toReal
        ≤ (μ Set.univ ^ (ENNReal.toReal 2)⁻¹ *
            ENNReal.ofReal (MR2 * Real.sqrt (b - a) * ‖z‖)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp [μ, Real.volume_Icc]) (by simp)) hbound
      _ = MR2 * (Real.sqrt (b - a) * Real.sqrt (b - a)) * ‖z‖ := by
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, ← one_div, hμ_univ,
            ENNReal.toReal_ofReal (by positivity)]
          ring
      _ = MR2 * (b - a) * ‖z‖ := by rw [Real.mul_self_sqrt (sub_nonneg.mpr hab)]
  have htri : (eLpNorm (piEvalSnd a b K x (⇑z)) 2 μ).toReal ≤
      (eLpNorm (fun s ↦ (K.Q2 s).toEuclideanLin x) 2 μ).toReal +
        (eLpNorm (fun s ↦ (K.S s).toEuclideanLin (z s)) 2 μ).toReal +
        (eLpNorm (fun s ↦ ∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) 2 μ).toReal +
        (eLpNorm (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) 2 μ).toReal := by
    have h123 : eLpNorm (piEvalSnd a b K x (⇑z)) 2 μ ≤
        eLpNorm (fun s ↦ (K.Q2 s).toEuclideanLin x) 2 μ +
          eLpNorm (fun s ↦ (K.S s).toEuclideanLin (z s)) 2 μ +
          eLpNorm (fun s ↦ ∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) 2 μ +
          eLpNorm (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) 2 μ := by
      have hfn : piEvalSnd a b K x (⇑z) =
          (fun s ↦ (K.Q2 s).toEuclideanLin x + (K.S s).toEuclideanLin (z s) +
            (∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) +
            (∫ η in s..b, (K.R2 s η).toEuclideanLin (z η))) :=
        funext (piEvalSnd_def a b K x (⇑z))
      rw [hfn]
      calc eLpNorm (fun s ↦ (K.Q2 s).toEuclideanLin x + (K.S s).toEuclideanLin (z s) +
            (∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) +
            (∫ η in s..b, (K.R2 s η).toEuclideanLin (z η))) 2 μ
          ≤ eLpNorm (fun s ↦ (K.Q2 s).toEuclideanLin x + (K.S s).toEuclideanLin (z s) +
              (∫ η in a..s, (K.R1 s η).toEuclideanLin (z η))) 2 μ +
            eLpNorm (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) 2 μ :=
              eLpNorm_add_le one_le_two
        _ ≤ eLpNorm (fun s ↦ (K.Q2 s).toEuclideanLin x + (K.S s).toEuclideanLin (z s)) 2 μ +
            eLpNorm (fun s ↦ ∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) 2 μ +
            eLpNorm (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) 2 μ := by
              gcongr
              exact eLpNorm_add_le one_le_two
        _ ≤ eLpNorm (fun s ↦ (K.Q2 s).toEuclideanLin x) 2 μ +
            eLpNorm (fun s ↦ (K.S s).toEuclideanLin (z s)) 2 μ +
            eLpNorm (fun s ↦ ∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) 2 μ +
            eLpNorm (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) 2 μ := by
              gcongr
              exact eLpNorm_add_le one_le_two
    have hne : eLpNorm (fun s ↦ (K.Q2 s).toEuclideanLin x) 2 μ +
        eLpNorm (fun s ↦ (K.S s).toEuclideanLin (z s)) 2 μ +
        eLpNorm (fun s ↦ ∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) 2 μ +
        eLpNorm (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) 2 μ ≠ ⊤ := by
      simp [h_term1.eLpNorm_ne_top, h_term2.eLpNorm_ne_top,
        h_term3.eLpNorm_ne_top, h_term4.eLpNorm_ne_top]
    calc (eLpNorm (piEvalSnd a b K x (⇑z)) 2 μ).toReal
        ≤ (eLpNorm (fun s ↦ (K.Q2 s).toEuclideanLin x) 2 μ +
            eLpNorm (fun s ↦ (K.S s).toEuclideanLin (z s)) 2 μ +
            eLpNorm (fun s ↦ ∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) 2 μ +
            eLpNorm (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) 2 μ).toReal :=
          ENNReal.toReal_mono hne h123
      _ = (eLpNorm (fun s ↦ (K.Q2 s).toEuclideanLin x) 2 μ).toReal +
            (eLpNorm (fun s ↦ (K.S s).toEuclideanLin (z s)) 2 μ).toReal +
            (eLpNorm (fun s ↦ ∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) 2 μ).toReal +
            (eLpNorm (fun s ↦ ∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) 2 μ).toReal := by
          repeat rw [ENNReal.toReal_add]
          all_goals simp [h_term1.eLpNorm_ne_top, h_term2.eLpNorm_ne_top,
            h_term3.eLpNorm_ne_top, h_term4.eLpNorm_ne_top]
  calc (eLpNorm (piEvalSnd a b K x (⇑z)) 2 μ).toReal
      ≤ C1 * ‖x‖ + MS * ‖z‖ + MR1 * (b - a) * ‖z‖ + MR2 * (b - a) * ‖z‖ := by linarith
    _ = C1 * ‖x‖ + C2 * ‖z‖ := by dsimp [C2]; ring
    _ ≤ C * ‖x‖ + C * ‖z‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = C * (‖x‖ + ‖z‖) := by ring

private noncomputable def piLinearMap {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K : PIParams a b m n) :
    CoupledState a b m n →ₗ[ℝ] CoupledState a b m n where
  toFun ξ :=
    let x := (WithLp.ofLp ξ).1
    let z := (WithLp.ofLp ξ).2
    WithLp.toLp 2 (piEvalFst a b K x (⇑z),
      ((memLp_piEvalSnd hab K).choose_spec.2 x z).1.toLp (piEvalSnd a b K x (⇑z)))
  map_add' ξ₁ ξ₂ := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, piEvalFst_def, map_add]
      have h1 : IntervalIntegrable (fun s ↦ (K.Q1 s).toEuclideanLin ((WithLp.ofLp ξ₁).2 s))
          volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact (integrableOn_matVec_Icc K.continuousOn_Q1 (WithLp.ofLp ξ₁).2).mono_set
          Ioc_subset_Icc_self
      have h2 : IntervalIntegrable (fun s ↦ (K.Q1 s).toEuclideanLin ((WithLp.ofLp ξ₂).2 s))
          volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact (integrableOn_matVec_Icc K.continuousOn_Q1 (WithLp.ofLp ξ₂).2).mono_set
          Ioc_subset_Icc_self
      have hae : ∀ᵐ s ∂volume, s ∈ uIoc a b →
          (K.Q1 s).toEuclideanLin (((WithLp.ofLp ξ₁).2 + (WithLp.ofLp ξ₂).2) s) =
            (K.Q1 s).toEuclideanLin ((WithLp.ofLp ξ₁).2 s) +
              (K.Q1 s).toEuclideanLin ((WithLp.ofLp ξ₂).2 s) := by
        have hcoe : ∀ᵐ s ∂volume.restrict (Icc a b),
            ((WithLp.ofLp ξ₁).2 + (WithLp.ofLp ξ₂).2) s =
              (WithLp.ofLp ξ₁).2 s + (WithLp.ofLp ξ₂).2 s :=
          Lp.coeFn_add (WithLp.ofLp ξ₁).2 (WithLp.ofLp ξ₂).2
        rw [ae_restrict_iff' measurableSet_Icc] at hcoe
        filter_upwards [hcoe] with s hs hsu
        rw [uIoc_of_le hab] at hsu
        rw [hs (Ioc_subset_Icc_self hsu), map_add]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_add h1 h2]
      abel
    · rw [Lp.ext_iff]
      have hcoe : ∀ᵐ s ∂volume.restrict (Icc a b),
          ((WithLp.ofLp ξ₁).2 + (WithLp.ofLp ξ₂).2) s =
            (WithLp.ofLp ξ₁).2 s + (WithLp.ofLp ξ₂).2 s :=
        Lp.coeFn_add (WithLp.ofLp ξ₁).2 (WithLp.ofLp ξ₂).2
      have h1 := MemLp.coeFn_toLp (((memLp_piEvalSnd hab K).choose_spec.2
        ((WithLp.ofLp (ξ₁ + ξ₂)).1) ((WithLp.ofLp (ξ₁ + ξ₂)).2)).1)
      have h2 := Lp.coeFn_add
        (((memLp_piEvalSnd hab K).choose_spec.2
          ((WithLp.ofLp ξ₁).1) ((WithLp.ofLp ξ₁).2)).1.toLp _)
        (((memLp_piEvalSnd hab K).choose_spec.2
          ((WithLp.ofLp ξ₂).1) ((WithLp.ofLp ξ₂).2)).1.toLp _)
      have h3 := MemLp.coeFn_toLp (((memLp_piEvalSnd hab K).choose_spec.2
        ((WithLp.ofLp ξ₁).1) ((WithLp.ofLp ξ₁).2)).1)
      have h4 := MemLp.coeFn_toLp (((memLp_piEvalSnd hab K).choose_spec.2
        ((WithLp.ofLp ξ₂).1) ((WithLp.ofLp ξ₂).2)).1)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hcoe, h1, h2, h3, h4] with
        s hs hcoe_s h1_s h2_s h3_s h4_s
      simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Pi.add_apply] at h1_s h2_s ⊢
      rw [h1_s, h2_s, h3_s, h4_s, piEvalSnd_def, piEvalSnd_def, piEvalSnd_def, hcoe_s,
        map_add, map_add]
      have hpair : Continuous (fun η : ℝ ↦ (s, η)) := by fun_prop
      have hr1_1 : IntervalIntegrable (fun η ↦ (K.R1 s η).toEuclideanLin ((WithLp.ofLp ξ₁).2 η))
          volume a s := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
        exact (integrableOn_matVec_Icc
          (K.continuousOn_R1.comp hpair.continuousOn (fun η hη ↦ ⟨hs, hη⟩))
          (WithLp.ofLp ξ₁).2).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
      have hr1_2 : IntervalIntegrable (fun η ↦ (K.R1 s η).toEuclideanLin ((WithLp.ofLp ξ₂).2 η))
          volume a s := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
        exact (integrableOn_matVec_Icc
          (K.continuousOn_R1.comp hpair.continuousOn (fun η hη ↦ ⟨hs, hη⟩))
          (WithLp.ofLp ξ₂).2).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
      have hr2_1 : IntervalIntegrable (fun η ↦ (K.R2 s η).toEuclideanLin ((WithLp.ofLp ξ₁).2 η))
          volume s b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
        exact (integrableOn_matVec_Icc
          (K.continuousOn_R2.comp hpair.continuousOn (fun η hη ↦ ⟨hs, hη⟩))
          (WithLp.ofLp ξ₁).2).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))
      have hr2_2 : IntervalIntegrable (fun η ↦ (K.R2 s η).toEuclideanLin ((WithLp.ofLp ξ₂).2 η))
          volume s b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
        exact (integrableOn_matVec_Icc
          (K.continuousOn_R2.comp hpair.continuousOn (fun η hη ↦ ⟨hs, hη⟩))
          (WithLp.ofLp ξ₂).2).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))
      have hae_as : ∀ᵐ η ∂volume, η ∈ uIoc a s →
          (K.R1 s η).toEuclideanLin (((WithLp.ofLp ξ₁).2 + (WithLp.ofLp ξ₂).2) η) =
            (K.R1 s η).toEuclideanLin ((WithLp.ofLp ξ₁).2 η) +
              (K.R1 s η).toEuclideanLin ((WithLp.ofLp ξ₂).2 η) := by
        rw [ae_restrict_iff' measurableSet_Icc] at hcoe
        filter_upwards [hcoe] with η hη hηu
        rw [uIoc_of_le hs.1] at hηu
        rw [hη (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2) hηu), map_add]
      have hae_sb : ∀ᵐ η ∂volume, η ∈ uIoc s b →
          (K.R2 s η).toEuclideanLin (((WithLp.ofLp ξ₁).2 + (WithLp.ofLp ξ₂).2) η) =
            (K.R2 s η).toEuclideanLin ((WithLp.ofLp ξ₁).2 η) +
              (K.R2 s η).toEuclideanLin ((WithLp.ofLp ξ₂).2 η) := by
        rw [ae_restrict_iff' measurableSet_Icc] at hcoe
        filter_upwards [hcoe] with η hη hηu
        rw [uIoc_of_le hs.2] at hηu
        rw [hη (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1) hηu), map_add]
      rw [intervalIntegral.integral_congr_ae hae_as, intervalIntegral.integral_add hr1_1 hr1_2,
        intervalIntegral.integral_congr_ae hae_sb, intervalIntegral.integral_add hr2_1 hr2_2]
      abel
  map_smul' c ξ := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, piEvalFst_def,
        map_smul, RingHom.id_apply]
      have hae : ∀ᵐ s ∂volume, s ∈ uIoc a b →
          (K.Q1 s).toEuclideanLin ((c • (WithLp.ofLp ξ).2) s) =
            c • (K.Q1 s).toEuclideanLin ((WithLp.ofLp ξ).2 s) := by
        have hcoe : ∀ᵐ s ∂volume.restrict (Icc a b),
            (c • (WithLp.ofLp ξ).2) s = c • (WithLp.ofLp ξ).2 s :=
          Lp.coeFn_smul c (WithLp.ofLp ξ).2
        rw [ae_restrict_iff' measurableSet_Icc] at hcoe
        filter_upwards [hcoe] with s hs hsu
        rw [uIoc_of_le hab] at hsu
        rw [hs (Ioc_subset_Icc_self hsu), map_smul]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_smul, smul_add]
    · rw [Lp.ext_iff]
      have hcoe : ∀ᵐ s ∂volume.restrict (Icc a b),
          (c • (WithLp.ofLp ξ).2) s = c • (WithLp.ofLp ξ).2 s :=
        Lp.coeFn_smul c (WithLp.ofLp ξ).2
      have h1 := MemLp.coeFn_toLp (((memLp_piEvalSnd hab K).choose_spec.2
        ((WithLp.ofLp (c • ξ)).1) ((WithLp.ofLp (c • ξ)).2)).1)
      have h2 := Lp.coeFn_smul c
        (((memLp_piEvalSnd hab K).choose_spec.2
          ((WithLp.ofLp ξ).1) ((WithLp.ofLp ξ).2)).1.toLp _)
      have h3 := MemLp.coeFn_toLp (((memLp_piEvalSnd hab K).choose_spec.2
        ((WithLp.ofLp ξ).1) ((WithLp.ofLp ξ).2)).1)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hcoe, h1, h2, h3] with
        s hs hcoe_s h1_s h2_s h3_s
      simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        RingHom.id_apply] at h1_s h2_s ⊢
      rw [h1_s, h2_s, h3_s, piEvalSnd_def, piEvalSnd_def, hcoe_s, map_smul, map_smul]
      have hae_as : ∀ᵐ η ∂volume, η ∈ uIoc a s →
          (K.R1 s η).toEuclideanLin ((c • (WithLp.ofLp ξ).2) η) =
            c • (K.R1 s η).toEuclideanLin ((WithLp.ofLp ξ).2 η) := by
        rw [ae_restrict_iff' measurableSet_Icc] at hcoe
        filter_upwards [hcoe] with η hη hηu
        rw [uIoc_of_le hs.1] at hηu
        rw [hη (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2) hηu), map_smul]
      have hae_sb : ∀ᵐ η ∂volume, η ∈ uIoc s b →
          (K.R2 s η).toEuclideanLin ((c • (WithLp.ofLp ξ).2) η) =
            c • (K.R2 s η).toEuclideanLin ((WithLp.ofLp ξ).2 η) := by
        rw [ae_restrict_iff' measurableSet_Icc] at hcoe
        filter_upwards [hcoe] with η hη hηu
        rw [uIoc_of_le hs.2] at hηu
        rw [hη (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1) hηu), map_smul]
      rw [intervalIntegral.integral_congr_ae hae_as, intervalIntegral.integral_smul,
        intervalIntegral.integral_congr_ae hae_sb, intervalIntegral.integral_smul]
      simp only [smul_add]

private lemma norm_piLinearMap_le {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K : PIParams a b m n)
    (ξ : CoupledState a b m n) :
    ‖piLinearMap hab K ξ‖ ≤
      2 * ((norm_piEvalFst_le hab K).choose + (memLp_piEvalSnd hab K).choose) * ‖ξ‖ := by
  set C1 := (norm_piEvalFst_le hab K).choose
  set C2 := (memLp_piEvalSnd hab K).choose
  have hC1 : 0 ≤ C1 := (norm_piEvalFst_le hab K).choose_spec.1
  have hC2 : 0 ≤ C2 := (memLp_piEvalSnd hab K).choose_spec.1
  set x := (WithLp.ofLp ξ).1
  set z := (WithLp.ofLp ξ).2
  have hsq_ξ : ‖ξ‖ ^ 2 = ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hx : ‖x‖ ≤ ‖ξ‖ := by
    nlinarith [norm_nonneg x, norm_nonneg z, norm_nonneg ξ]
  have hz : ‖z‖ ≤ ‖ξ‖ := by
    nlinarith [norm_nonneg x, norm_nonneg z, norm_nonneg ξ]
  set y1 := piEvalFst a b K x (⇑z)
  set y2 := ((memLp_piEvalSnd hab K).choose_spec.2 x z).1.toLp (piEvalSnd a b K x (⇑z))
  have hf1 : ‖y1‖ ≤ C1 * (‖x‖ + ‖z‖) :=
    (norm_piEvalFst_le hab K).choose_spec.2 x z
  have hf2 : ‖y2‖ ≤ C2 * (‖x‖ + ‖z‖) := by
    rw [Lp.norm_toLp]
    exact ((memLp_piEvalSnd hab K).choose_spec.2 x z).2
  have hsq_out : ‖piLinearMap hab K ξ‖ ^ 2 = ‖y1‖ ^ 2 + ‖y2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    rfl
  have hw_le : ‖piLinearMap hab K ξ‖ ≤ ‖y1‖ + ‖y2‖ := by
    nlinarith [norm_nonneg y1, norm_nonneg y2, norm_nonneg (piLinearMap hab K ξ)]
  calc ‖piLinearMap hab K ξ‖ ≤ ‖y1‖ + ‖y2‖ := hw_le
    _ ≤ C1 * (‖x‖ + ‖z‖) + C2 * (‖x‖ + ‖z‖) := add_le_add hf1 hf2
    _ ≤ C1 * (‖ξ‖ + ‖ξ‖) + C2 * (‖ξ‖ + ‖ξ‖) := by gcongr
    _ = 2 * (C1 + C2) * ‖ξ‖ := by ring

public section

/-- Bounded linear partial integral operator `\mathcal{P}_{\{P, Q_1, Q_2, S, R_1, R_2\}}`
acting on `CoupledState a b m n = ℝ^m × L₂^n([a, b])`. -/
noncomputable def piOp {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K : PIParams a b m n) :
    CoupledState a b m n →L[ℝ] CoupledState a b m n :=
  LinearMap.mkContinuous (piLinearMap hab K)
    (2 * ((norm_piEvalFst_le hab K).choose + (memLp_piEvalSnd hab K).choose))
    (norm_piLinearMap_le hab K)

/-- First (finite-dimensional) component of `(piOp hab K ξ)`. -/
theorem piOp_apply_fst {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K : PIParams a b m n)
    (ξ : CoupledState a b m n) :
    (WithLp.ofLp (piOp hab K ξ)).1 = piEvalFst a b K (WithLp.ofLp ξ).1 (⇑(WithLp.ofLp ξ).2) := by
  simp only [piOp, piLinearMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Almost-everywhere evaluation of the spatial `L₂` component of `(piOp hab K ξ)` on `[a, b]`. -/
theorem piOp_apply_snd_ae {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K : PIParams a b m n)
    (ξ : CoupledState a b m n) :
    ∀ᵐ s ∂volume.restrict (Icc a b),
      (WithLp.ofLp (piOp hab K ξ)).2 s =
        piEvalSnd a b K (WithLp.ofLp ξ).1 (⇑(WithLp.ofLp ξ).2) s :=
  MemLp.coeFn_toLp (((memLp_piEvalSnd hab K).choose_spec.2
    (WithLp.ofLp ξ).1 (WithLp.ofLp ξ).2).1)

/-- Linearity of `piOp` in the parameter tuple `K₁ + K₂`. -/
theorem piOp_add {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K₁ K₂ : PIParams a b m n) :
    piOp hab (K₁ + K₂) = piOp hab K₁ + piOp hab K₂ := by
  refine ContinuousLinearMap.ext fun ξ ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp only [add_apply, WithLp.ofLp_add, Prod.fst_add,
      piOp_apply_fst, piEvalFst_def]
    have h1 : IntervalIntegrable (fun s ↦ (K₁.Q1 s).toEuclideanLin ((WithLp.ofLp ξ).2 s))
        volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact (integrableOn_matVec_Icc K₁.continuousOn_Q1 (WithLp.ofLp ξ).2).mono_set
        Ioc_subset_Icc_self
    have h2 : IntervalIntegrable (fun s ↦ (K₂.Q1 s).toEuclideanLin ((WithLp.ofLp ξ).2 s))
        volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact (integrableOn_matVec_Icc K₂.continuousOn_Q1 (WithLp.ofLp ξ).2).mono_set
        Ioc_subset_Icc_self
    have hadd_f : (K₁ + K₂).P = K₁.P + K₂.P := rfl
    have hadd_q : ∀ s, (K₁ + K₂).Q1 s = K₁.Q1 s + K₂.Q1 s := fun _ ↦ rfl
    simp only [hadd_f, hadd_q, map_add, LinearMap.add_apply, intervalIntegral.integral_add h1 h2]
    abel
  · rw [Lp.ext_iff]
    have h1 := piOp_apply_snd_ae hab (K₁ + K₂) ξ
    have h2 := Lp.coeFn_add (WithLp.ofLp (piOp hab K₁ ξ)).2 (WithLp.ofLp (piOp hab K₂ ξ)).2
    have h3 := piOp_apply_snd_ae hab K₁ ξ
    have h4 := piOp_apply_snd_ae hab K₂ ξ
    filter_upwards [ae_restrict_mem measurableSet_Icc, h1, h2, h3, h4] with s hs h1_s h2_s h3_s h4_s
    simp only [add_apply, WithLp.ofLp_add, Prod.snd_add, Pi.add_apply] at h2_s ⊢
    rw [h1_s, h2_s, h3_s, h4_s, piEvalSnd_def, piEvalSnd_def, piEvalSnd_def]
    have hpair : Continuous (fun η : ℝ ↦ (s, η)) := by fun_prop
    have hr1_1 : IntervalIntegrable (fun η ↦ (K₁.R1 s η).toEuclideanLin ((WithLp.ofLp ξ).2 η))
        volume a s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
      exact (integrableOn_matVec_Icc
        (K₁.continuousOn_R1.comp hpair.continuousOn (fun η hη ↦ ⟨hs, hη⟩))
        (WithLp.ofLp ξ).2).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
    have hr1_2 : IntervalIntegrable (fun η ↦ (K₂.R1 s η).toEuclideanLin ((WithLp.ofLp ξ).2 η))
        volume a s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
      exact (integrableOn_matVec_Icc
        (K₂.continuousOn_R1.comp hpair.continuousOn (fun η hη ↦ ⟨hs, hη⟩))
        (WithLp.ofLp ξ).2).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
    have hr2_1 : IntervalIntegrable (fun η ↦ (K₁.R2 s η).toEuclideanLin ((WithLp.ofLp ξ).2 η))
        volume s b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
      exact (integrableOn_matVec_Icc
        (K₁.continuousOn_R2.comp hpair.continuousOn (fun η hη ↦ ⟨hs, hη⟩))
        (WithLp.ofLp ξ).2).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))
    have hr2_2 : IntervalIntegrable (fun η ↦ (K₂.R2 s η).toEuclideanLin ((WithLp.ofLp ξ).2 η))
        volume s b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
      exact (integrableOn_matVec_Icc
        (K₂.continuousOn_R2.comp hpair.continuousOn (fun η hη ↦ ⟨hs, hη⟩))
        (WithLp.ofLp ξ).2).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))
    have hq2 : (K₁ + K₂).Q2 s = K₁.Q2 s + K₂.Q2 s := rfl
    have hs_eq : (K₁ + K₂).S s = K₁.S s + K₂.S s := rfl
    have hr1_eq : ∀ η, (K₁ + K₂).R1 s η = K₁.R1 s η + K₂.R1 s η := fun _ ↦ rfl
    have hr2_eq : ∀ η, (K₁ + K₂).R2 s η = K₁.R2 s η + K₂.R2 s η := fun _ ↦ rfl
    simp only [hq2, hs_eq, hr1_eq, hr2_eq, map_add, LinearMap.add_apply,
      intervalIntegral.integral_add hr1_1 hr1_2, intervalIntegral.integral_add hr2_1 hr2_2]
    abel

/-- Scalar homogeneity of `piOp` in the parameter tuple `c • K`. -/
theorem piOp_smul {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (c : ℝ) (K : PIParams a b m n) :
    piOp hab (c • K) = c • piOp hab K := by
  refine ContinuousLinearMap.ext fun ξ ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp only [smul_apply, WithLp.ofLp_smul, Prod.smul_fst,
      piOp_apply_fst, piEvalFst_def]
    have hp : (c • K).P = c • K.P := rfl
    have hq : ∀ s, (c • K).Q1 s = c • K.Q1 s := fun _ ↦ rfl
    simp only [hp, hq, map_smul, LinearMap.smul_apply, intervalIntegral.integral_smul, smul_add]
  · rw [Lp.ext_iff]
    have h1 := piOp_apply_snd_ae hab (c • K) ξ
    have h2 := Lp.coeFn_smul c (WithLp.ofLp (piOp hab K ξ)).2
    have h3 := piOp_apply_snd_ae hab K ξ
    filter_upwards [ae_restrict_mem measurableSet_Icc, h1, h2, h3] with s hs h1_s h2_s h3_s
    simp only [smul_apply, WithLp.ofLp_smul, Prod.smul_snd, Pi.smul_apply]
      at h2_s ⊢
    rw [h1_s, h2_s, h3_s, piEvalSnd_def, piEvalSnd_def]
    have hq2 : (c • K).Q2 s = c • K.Q2 s := rfl
    have hs_eq : (c • K).S s = c • K.S s := rfl
    have hr1_eq : ∀ η, (c • K).R1 s η = c • K.R1 s η := fun _ ↦ rfl
    have hr2_eq : ∀ η, (c • K).R2 s η = c • K.R2 s η := fun _ ↦ rfl
    simp only [hq2, hs_eq, hr1_eq, hr2_eq, map_smul, LinearMap.smul_apply,
      intervalIntegral.integral_smul, smul_add]

/-- Negation of `piOp` in the parameter tuple `-K`. -/
theorem piOp_neg {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K : PIParams a b m n) :
    piOp hab (-K) = -piOp hab K := by
  have h : -K = (-1 : ℝ) • K :=
    PIParams.ext (neg_one_smul ℝ K.P).symm (funext fun s ↦ (neg_one_smul ℝ (K.Q1 s)).symm)
      (funext fun s ↦ (neg_one_smul ℝ (K.Q2 s)).symm) (funext fun s ↦ (neg_one_smul ℝ (K.S s)).symm)
      (funext fun s ↦ funext fun η ↦ (neg_one_smul ℝ (K.R1 s η)).symm)
      (funext fun s ↦ funext fun η ↦ (neg_one_smul ℝ (K.R2 s η)).symm)
  rw [h, piOp_smul hab (-1 : ℝ) K, neg_one_smul]

/-- Subtraction of `piOp` in the parameter tuple `K₁ - K₂`. -/
theorem piOp_sub {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K₁ K₂ : PIParams a b m n) :
    piOp hab (K₁ - K₂) = piOp hab K₁ - piOp hab K₂ := by
  change piOp hab (K₁ + -K₂) = _
  rw [piOp_add hab K₁ (-K₂), piOp_neg hab K₂, sub_eq_add_neg]

end

end Papers.arxiv_1812_07186
