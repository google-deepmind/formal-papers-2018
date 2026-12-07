module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilel Selmi, "Multifractal dimensions for
   projections of measures", arXiv:1806.04636, https://arxiv.org/abs/1806.04636, DOI:
   https://doi.org/10.5269/bspm.44913. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_04636.ProjectionMeasure

import PaperLib.MeasureTheory.Geometric.SubspaceBall
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Kernel and Convolution Equivalence Between Grassmannian and Radial Kernels

Formalization of the Section 4 two-sided equivalence between the Grassmannian projection kernel
`\overline{\phi}_r^m` and the radial kernel `\phi_r^m` (and their convolutions `\mu *
\overline{\phi}_r^m \asymp \mu * \phi_r^m`) from Bilel Selmi, *Multifractal dimensions for
projections of measures* (`arXiv:1806.04636v2`, `main.tex`,
lines 1070–1088), proved under standard Lean axioms.

## Source correspondence

- `main.tex:1070-1071`: `exists_bounds_grassmannKernel`.
- `main.tex:1075-1078`: `exists_bounds_grassmannConv`.

## Formalization notes

None.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1806_04636

section KernelEquivalence

private lemma grassmannianMeasure_ball_eq_e0 {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (t : ℝ) :
    grassmannianMeasure n m hm {P | ‖P.1 u‖ ≤ t} =
      grassmannianMeasure n m hm
        {P | ‖P.1 (EuclideanSpace.single ⟨0, lt_of_lt_of_le hm1 hm⟩ 1)‖ ≤ t} := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, lt_of_lt_of_le hm1 hm⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let P_e := stdCoordProj n 1 (hm1.trans hm)
  let P_u : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨(ℝ ∙ u).starProjection, starProjection_mem_projectionGrassmannian_iff.mpr
      (finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hu]; norm_num)))⟩
  obtain ⟨R, hR⟩ := exists_orthConjProj_eq P_e P_u
  have hPe : P_e.1 e₀ = e₀ := by
    rw [coe_stdCoordProj]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨0, rfl⟩)
  have hUe : orthToLinearIsometryEquiv R e₀ ∈ ℝ ∙ u := by
    have hfix : P_u.1 (orthToLinearIsometryEquiv R e₀) = orthToLinearIsometryEquiv R e₀ := by
      rw [← hR, orthConjProj_apply, LinearIsometryEquiv.symm_apply_apply, hPe]
    rw [← hfix]; exact Submodule.starProjection_apply_mem (ℝ ∙ u) _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hUe
  have hca : |c| = 1 := by
    have hn := congrArg norm hc
    rwa [norm_smul, hu, Real.norm_eq_abs, mul_one,
      (orthToLinearIsometryEquiv R).norm_map, he₀] at hn
  have hsymm : (orthToLinearIsometryEquiv R⁻¹).symm e₀ = orthToLinearIsometryEquiv R e₀ := by
    rw [map_inv]; rfl
  have hpre : {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m | ‖P.1 u‖ ≤ t} =
      (orthConjProj R⁻¹) ⁻¹'
        {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m | ‖P.1 e₀‖ ≤ t} := by
    ext P; simp only [Set.mem_preimage, Set.mem_ofPred_eq, orthConjProj_apply, hsymm,
      (orthToLinearIsometryEquiv R⁻¹).norm_map, ← hc, map_smul, norm_smul, Real.norm_eq_abs,
      hca, one_mul]
  rw [hpre]
  exact (measurePreserving_orthConjProj n m hm R⁻¹).measure_preimage
    ((isClosed_pair_norm_apply_le n m t).preimage
      (continuous_const.prodMk continuous_id)).measurableSet.nullMeasurableSet

private lemma grassmannianMeasure_e0_eq_stdGaussian {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    grassmannianMeasure n m hm
        {P | ‖P.1 (EuclideanSpace.single ⟨0, lt_of_lt_of_le hm1 hm⟩ 1)‖ ≤ t} =
      stdGaussianMatrixMeasure n 1
        {G | ∑ i : Fin m, (G (Fin.castLE hm i) 0) ^ 2 ≤
          t ^ 2 * ∑ i : Fin n, (G i 0) ^ 2} := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, lt_of_lt_of_le hm1 hm⟩ 1
  let P₀ := stdCoordProj n m hm
  let colVec : Matrix (Fin n) (Fin 1) ℝ → EuclideanSpace ℝ (Fin n) :=
    fun G ↦ WithLp.toLp 2 fun i ↦ G i 0
  have hcol_cont : Continuous colVec := (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  have hcol_mul : ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ) (G : Matrix (Fin n) (Fin 1) ℝ),
      colVec ((Q : Matrix (Fin n) (Fin n) ℝ) * G) = orthToLinearIsometryEquiv Q (colVec G) := by
    intro Q G; rw [orthToLinearIsometryEquiv_apply]; apply WithLp.ofLp_injective 2; funext i
    simp [colVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  let S : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin 1) ℝ) :=
    {p | ‖P₀.1 (orthToLinearIsometryEquiv p.1⁻¹ (colVec p.2))‖ ≤ t * ‖colVec p.2‖}
  have hS_closed : IsClosed S :=
    isClosed_le (P₀.1.continuous.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))).isBoundedBilinearMap.continuous.comp
      (((continuous_orthToLinearIsometryEquiv n).comp
        (continuous_inv.comp continuous_fst)).prodMk (hcol_cont.comp continuous_snd)))).norm
      (continuous_const.mul (hcol_cont.comp continuous_snd).norm)
  have hLHS : ((orthogonalHaarProbMeasure n).prod (stdGaussianMatrixMeasure n 1)) S =
      stdGaussianMatrixMeasure n 1
        {G | ∑ i : Fin m, (G (Fin.castLE hm i) 0) ^ 2 ≤ t ^ 2 * ∑ i : Fin n, (G i 0) ^ 2} := by
    rw [Measure.prod_apply hS_closed.measurableSet]
    have hinner : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        stdGaussianMatrixMeasure n 1 (Prod.mk Q ⁻¹' S) = stdGaussianMatrixMeasure n 1
          {G | ∑ i : Fin m, (G (Fin.castLE hm i) 0) ^ 2 ≤
            t ^ 2 * ∑ i : Fin n, (G i 0) ^ 2} := by
      intro Q
      have hpre : Prod.mk Q ⁻¹' S =
          (fun G : Matrix (Fin n) (Fin 1) ℝ ↦
            ((Q⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * G) ⁻¹'
            {G | ∑ i : Fin m, (G (Fin.castLE hm i) 0) ^ 2 ≤
              t ^ 2 * ∑ i : Fin n, (G i 0) ^ 2} := by
        ext G; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
        let Qm : Matrix (Fin n) (Fin n) ℝ := (Q⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ)
        have hinv := hcol_mul Q⁻¹ G
        rw [← (orthToLinearIsometryEquiv Q⁻¹).norm_map (colVec G), ← hinv]
        have hsq : ‖P₀.1 (colVec (Qm * G))‖ ≤ t * ‖colVec (Qm * G)‖ ↔
            ‖P₀.1 (colVec (Qm * G))‖ ^ 2 ≤ t ^ 2 * ‖colVec (Qm * G)‖ ^ 2 := by
          rw [← mul_pow]
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).symm
        have h1 : ‖P₀.1 (colVec (Qm * G))‖ ^ 2 =
            ∑ i : Fin m, ((Qm * G) (Fin.castLE hm i) 0) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp_rw [P₀, stdCoordProj_apply_ofLp]
          have hsq_ite : ∀ i : Fin n, (if i.1 < m then (colVec (Qm * G)).ofLp i else 0) ^ 2 =
              if i.1 < m then (Qm * G) i 0 ^ 2 else 0 := fun i ↦ by
            split_ifs <;> simp [colVec]
          simp_rw [hsq_ite, ← Finset.sum_filter]
          refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro b _; exact ⟨Fin.castLE hm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
          · intro _ _; rfl
        have h2 : ‖colVec (Qm * G)‖ ^ 2 = ∑ i : Fin n, ((Qm * G) i 0) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
        rw [hsq, h1, h2]
      have hm_set : MeasurableSet {G : Matrix (Fin n) (Fin 1) ℝ |
          ∑ i : Fin m, (G (Fin.castLE hm i) 0) ^ 2 ≤ t ^ 2 * ∑ i : Fin n, (G i 0) ^ 2} :=
        (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
      rw [hpre, (measurePreserving_mul_stdGaussianMatrixMeasure n 1 Q⁻¹).measure_preimage
        hm_set.nullMeasurableSet]
    simp_rw [hinner]; simp
  have hRHS : ((orthogonalHaarProbMeasure n).prod (stdGaussianMatrixMeasure n 1)) S =
      grassmannianMeasure n m hm {P | ‖P.1 e₀‖ ≤ t} := by
    rw [Measure.prod_apply_symm hS_closed.measurableSet]
    have hae : ∀ᵐ G ∂stdGaussianMatrixMeasure n 1,
        orthogonalHaarProbMeasure n ((fun Q ↦ (Q, G)) ⁻¹' S) =
          grassmannianMeasure n m hm {P | ‖P.1 e₀‖ ≤ t} := by
      filter_upwards [ae_det_leadingMinor_ne_zero_stdGaussianMatrixMeasure n 1 (hm1.trans hm)]
        with G hdet
      have hG0 : colVec G ≠ 0 := fun h0 ↦ by
        have hv : G ⟨0, lt_of_lt_of_le hm1 hm⟩ 0 = 0 := by
          simpa [colVec] using congrFun (congrArg WithLp.ofLp h0) ⟨0, lt_of_lt_of_le hm1 hm⟩
        rw [Matrix.det_unique] at hdet
        exact hdet hv
      have hnorm_pos : 0 < ‖colVec G‖ := norm_pos_iff.mpr hG0
      let u := ‖colVec G‖⁻¹ • colVec G
      have hu : ‖u‖ = 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hpre : (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Q, G)) ⁻¹' S =
          (fun Q ↦ orthConjProj Q P₀) ⁻¹'
            {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m | ‖P.1 u‖ ≤ t} := by
        ext Q; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, orthConjProj_apply,
          (orthToLinearIsometryEquiv Q).norm_map, map_inv, LinearIsometryEquiv.coe_inv]
        have hsc : ‖P₀.1 ((orthToLinearIsometryEquiv Q).symm u)‖ =
            ‖colVec G‖⁻¹ * ‖P₀.1 ((orthToLinearIsometryEquiv Q).symm (colVec G))‖ := by
          simp [u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
        rw [hsc, inv_mul_le_iff₀ hnorm_pos, mul_comm t]
      have hm_u : MeasurableSet
          {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m | ‖P.1 u‖ ≤ t} :=
        ((isClosed_pair_norm_apply_le n m t).preimage
          (continuous_const.prodMk continuous_id)).measurableSet
      rw [hpre, ← Measure.map_apply (measurable_orthConjProj_left P₀) hm_u,
        ← grassmannianMeasure_def n m hm, grassmannianMeasure_ball_eq_e0 hm1 hm hu t]
    rw [lintegral_congr_ae hae]; simp [e₀]
  exact hRHS.symm.trans hLHS

private lemma stdGaussianMatrixMeasure_cone_bounds {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (c₁ * t ^ m) ≤ stdGaussianMatrixMeasure n 1
        {G | ∑ i : Fin m, (G (Fin.castLE hmn.le i) 0) ^ 2 ≤ t ^ 2 * ∑ i : Fin n, (G i 0) ^ 2} ∧
      stdGaussianMatrixMeasure n 1
        {G | ∑ i : Fin m, (G (Fin.castLE hmn.le i) 0) ^ 2 ≤ t ^ 2 * ∑ i : Fin n, (G i 0) ^ 2} ≤
        ENNReal.ofReal (c₂ * t ^ m) := by
  let hm := hmn.le
  let γm : Measure (EuclideanSpace ℝ (Fin m)) :=
    (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 1).map (WithLp.toLp 2)
  let γr : Measure (Fin (n - m) → ℝ) :=
    Measure.pi fun _ : Fin (n - m) ↦ ProbabilityTheory.gaussianReal 0 1
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have : IsProbabilityMeasure γm :=
    (Measure.isProbabilityMeasure_map_iff htoLp_meas.aemeasurable).2 inferInstance
  let Φ : Matrix (Fin n) (Fin 1) ℝ → EuclideanSpace ℝ (Fin m) × (Fin (n - m) → ℝ) :=
    fun G ↦ (WithLp.toLp 2 fun i : Fin m ↦ G (Fin.castLE hm i) 0,
      fun j : Fin (n - m) ↦ G ⟨m + j.1, by omega⟩ 0)
  have hΦ_meas : Measurable Φ := by
    refine Measurable.prodMk (htoLp_meas.comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop))
      (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  let eM : (Fin n × Fin 1 → ℝ) ≃ᵐ Matrix (Fin n) (Fin 1) ℝ :=
    { toFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
      invFun := fun G p ↦ G p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := by
        rw [Matrix.measurable_iff]; intro i j; exact measurable_pi_apply (i, j)
      measurable_invFun := Measurable.of_eval fun _ ↦ Matrix.measurable_apply }
  have hΦ_mp : MeasurePreserving Φ (stdGaussianMatrixMeasure n 1) (γm.prod γr) := by
    let p : Fin n × Fin 1 → Prop := fun q ↦ q.1.1 < m
    let e₁ : Fin m ≃ {q : Fin n × Fin 1 // p q} :=
      { toFun := fun i ↦ ⟨(Fin.castLE hm i, 0), Fin.is_lt i⟩
        invFun := fun q ↦ ⟨q.1.1.1, q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun q ↦ by ext <;> simp [Fin.fin_one_eq_zero] }
    let e₂ : Fin (n - m) ≃ {q : Fin n × Fin 1 // ¬ p q} :=
      { toFun := fun j ↦ ⟨(⟨m + j.1, by omega⟩, 0), by simp [p]⟩
        invFun := fun q ↦ ⟨q.1.1.1 - m, by have := q.2; simp only [p, not_lt] at this; omega⟩
        left_inv := fun j ↦ by ext; simp
        right_inv := fun q ↦ by
          have hq : m ≤ q.1.1.1 := not_lt.mp q.2
          exact Subtype.ext (Prod.ext (Fin.ext (by dsimp [p]; omega))
            (Fin.ext (by simp [Fin.fin_one_eq_zero]))) }
    have hcomp := (((MeasurePreserving.mk htoLp_meas (rfl : γm = _)).comp
      (measurePreserving_piCongrLeft _ e₁).symm).prod
      (measurePreserving_piCongrLeft _ e₂).symm).comp
      (measurePreserving_piEquivPiSubtypeProd
        (fun _ : Fin n × Fin 1 ↦ ProbabilityTheory.gaussianReal 0 1) p)
    refine ⟨hΦ_meas, ?_⟩; rw [stdGaussianMatrixMeasure_def]
    change Measure.map Φ ((Measure.pi _).map eM) = γm.prod γr
    rw [Measure.map_map hΦ_meas eM.measurable, ← hcomp.map_eq]
    congr 1
  let eIdx : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    { toFun := Sum.elim (Fin.castLE hm) (fun j ↦ ⟨m + j.1, by omega⟩)
      invFun := fun i ↦ if h : i.1 < m then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - m, by omega⟩
      left_inv := fun x ↦ by
        rcases x with i | j
        · simp [Fin.is_lt i]
        · simp
      right_inv := fun i ↦ by
        by_cases h : i.1 < m
        · simp [h]
        · simp [h, Fin.ext_iff]; omega }
  let S : (Fin (n - m) → ℝ) → ℝ := fun y ↦ ∑ j : Fin (n - m), (y j) ^ 2
  have hsplit_sum : ∀ G : Matrix (Fin n) (Fin 1) ℝ,
      ∑ i : Fin n, (G i 0) ^ 2 = ‖(Φ G).1‖ ^ 2 + S (Φ G).2 := by
    intro G
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_equiv eIdx.symm (fun i ↦ G i 0 ^ 2)
      (Sum.elim (fun i ↦ G (Fin.castLE hm i) 0 ^ 2) (fun j ↦ G ⟨m + j.1, by omega⟩ 0 ^ 2))
      (fun i ↦ by
        dsimp [eIdx]; split_ifs with h
        · rfl
        · dsimp only [Sum.elim_inr]
          have hid : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          rw [hid]),
      Fintype.sum_sum_type]; rfl
  have hvol_m : ∀ {R : ℝ} (hR : 0 ≤ R),
      (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))
        (WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R) =
      ENNReal.ofReal (EuclideanSpace.unitBallVolume m * R ^ m) := by
    intro R hR
    have hpre := (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
      ((measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin m))) (ε := R)).preimage
        htoLp_meas).nullMeasurableSet
    rw [← volume_pi, ← hpre]
    exact EuclideanSpace.volume_closedBall_eq_ofReal m hR
  have hγm_le : ∀ {R : ℝ}, 0 ≤ R →
      γm (Metric.closedBall 0 R) ≤ ENNReal.ofReal (EuclideanSpace.unitBallVolume m * R ^ m) := by
    intro R hR
    rw [Measure.map_apply htoLp_meas measurableSet_closedBall,
      TauCeti.Probability.pi_gaussianReal_eq_withDensity,
      withDensity_apply _ (measurableSet_closedBall.preimage htoLp_meas), ← hvol_m hR]
    calc ∫⁻ x in WithLp.toLp 2 ⁻¹' Metric.closedBall 0 R,
          ENNReal.ofReal (∏ i, ProbabilityTheory.gaussianPDFReal 0 1 (x i))
          ∂(Measure.pi fun _ ↦ volume)
        ≤ ∫⁻ _ in WithLp.toLp 2 ⁻¹' Metric.closedBall 0 R, 1 ∂(Measure.pi fun _ ↦ volume) := by
          refine setLIntegral_mono' (measurableSet_closedBall.preimage htoLp_meas)
            fun x _ ↦ ENNReal.ofReal_le_one.mpr ?_
          rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one, Fintype.card_fin]
          have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
          have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have hsum_nn : 0 ≤ ∑ i : Fin m, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
          exact (mul_le_of_le_one_left (Real.exp_pos _).le
            (Real.rpow_le_one_of_one_le_of_nonpos h2pi (by linarith))).trans
            (Real.exp_le_one_iff.mpr (by linarith))
      _ = _ := by simp
  have hγm_ge : ∀ {R : ℝ}, 0 ≤ R → R ≤ 1 →
      ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-1 / 2) *
        EuclideanSpace.unitBallVolume m * R ^ m) ≤ γm (Metric.closedBall 0 R) := by
    intro R hR hR1
    rw [Measure.map_apply htoLp_meas measurableSet_closedBall,
      TauCeti.Probability.pi_gaussianReal_eq_withDensity,
      withDensity_apply _ (measurableSet_closedBall.preimage htoLp_meas)]
    have hmul_eq : ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-1 / 2) *
          EuclideanSpace.unitBallVolume m * R ^ m) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-1 / 2)) *
          ENNReal.ofReal (EuclideanSpace.unitBallVolume m * R ^ m) := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
    rw [hmul_eq, ← hvol_m hR, ← setLIntegral_const]
    refine setLIntegral_mono' (measurableSet_closedBall.preimage htoLp_meas) fun x hx ↦
      ENNReal.ofReal_le_ofReal ?_
    rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hmem : ‖WithLp.toLp 2 x‖ ≤ R := by simpa [Metric.mem_closedBall] using hx
    have hx_norm : ∑ i : Fin m, (x i) ^ 2 ≤ 1 := by
      simpa [EuclideanSpace.real_norm_sq_eq] using
        (pow_le_pow_left₀ (norm_nonneg _) hmem 2).trans (pow_le_one₀ hR hR1)
    linarith
  have hY_pos : 0 < γr {y | 1 ≤ S y} := by
    let j₀ : Fin (n - m) := ⟨0, Nat.sub_pos_of_lt hmn⟩
    have hsub : (fun y : Fin (n - m) → ℝ ↦ y j₀) ⁻¹' Set.Ici 1 ⊆ {y | 1 ≤ S y} := fun y hy ↦
      (by nlinarith [show (1 : ℝ) ≤ y j₀ from hy] : (1 : ℝ) ≤ (y j₀) ^ 2).trans
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ j₀))
    have hpos : 0 < ProbabilityTheory.gaussianReal 0 1 (Set.Ici 1) := by
      rw [ProbabilityTheory.gaussianReal_apply 0 one_ne_zero,
        setLIntegral_pos_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)]
      have heq : Function.support (ProbabilityTheory.gaussianPDF 0 1) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun u ↦
          (ProbabilityTheory.gaussianPDF_pos 0 one_ne_zero u).ne'
      rw [heq, Set.univ_inter]; simp [Real.volume_Ici]
    exact hpos.trans_le
      (((measurePreserving_eval (fun _ : Fin (n - m) ↦ ProbabilityTheory.gaussianReal 0 1)
        j₀).measure_preimage measurableSet_Ici.nullMeasurableSet).symm.trans_le
        (measure_mono hsub))
  have hY_meas : Measurable (fun y : Fin (n - m) → ℝ ↦ Real.sqrt (S y) ^ m) :=
    (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2).sqrt.pow_const m
  have hY_int : Integrable (fun y : Fin (n - m) → ℝ ↦ Real.sqrt (S y) ^ m) γr := by
    have hn0 : (Finset.univ : Finset (Fin (n - m))).Nonempty :=
      ⟨⟨0, Nat.sub_pos_of_lt hmn⟩, Finset.mem_univ _⟩
    have hcomp_int : ∀ j : Fin (n - m), Integrable (fun y : Fin (n - m) → ℝ ↦ |y j| ^ m) γr :=
      fun j ↦ by
        simpa [Real.norm_eq_abs] using
          ((ProbabilityTheory.memLp_id_gaussianReal m).comp_measurePreserving
            (measurePreserving_eval _ j)).integrable_norm_pow (by omega : m ≠ 0)
    have hsum_int : Integrable (fun y : Fin (n - m) → ℝ ↦
        Real.sqrt (n - m : ℝ) ^ m * ∑ j : Fin (n - m), |y j| ^ m) γr :=
      (integrable_finsetSum _ fun j _ ↦ hcomp_int j).const_mul _
    refine hsum_int.mono' hY_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) m)]
    let M := Finset.univ.sup' hn0 fun j ↦ |y j|
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hn0 fun j ↦ |y j|
    have hS_le : S y ≤ ((n : ℝ) - m) * M ^ 2 := by
      calc S y = ∑ j : Fin (n - m), |y j| ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [sq_abs]
        _ ≤ ∑ _j : Fin (n - m), M ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (Finset.le_sup' (fun k ↦ |y k|)
              (Finset.mem_univ j)) 2
        _ = ((n : ℝ) - m) * M ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub hmn.le]
    have hM_nn : 0 ≤ M := by
      rw [show M = |y j₀| from hj₀]
      exact abs_nonneg _
    have hsq_le : Real.sqrt (S y) ≤ Real.sqrt ((n : ℝ) - m) * M :=
      (Real.sqrt_le_sqrt hS_le).trans_eq (by
        rw [Real.sqrt_mul (sub_nonneg.mpr (Nat.cast_le.mpr hmn.le)), Real.sqrt_sq hM_nn])
    calc Real.sqrt (S y) ^ m ≤ (Real.sqrt ((n : ℝ) - m) * M) ^ m :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le m
      _ = Real.sqrt ((n : ℝ) - m) ^ m * |y j₀| ^ m := by
          rw [mul_pow, show M = |y j₀| from hj₀]
      _ ≤ Real.sqrt ((n : ℝ) - m) ^ m * ∑ j : Fin (n - m), |y j| ^ m :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j ↦ |y j| ^ m)
              (fun j _ ↦ pow_nonneg (abs_nonneg _) m) (Finset.mem_univ j₀))
            (pow_nonneg (Real.sqrt_nonneg _) m)
  let M_Y : ℝ := (∫⁻ y, ENNReal.ofReal (Real.sqrt (S y) ^ m) ∂γr).toReal
  have hMY_eq : ∫⁻ y, ENNReal.ofReal (Real.sqrt (S y) ^ m) ∂γr = ENNReal.ofReal M_Y :=
    (ENNReal.ofReal_toReal hY_int.lintegral_lt_top.ne).symm
  have hvol_pos : 0 < EuclideanSpace.unitBallVolume m := EuclideanSpace.unitBallVolume_pos m
  let c₁ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-1 / 2) *
    EuclideanSpace.unitBallVolume m * (γr {y | 1 ≤ S y}).toReal
  let c₂ : ℝ := max (2 ^ m) (EuclideanSpace.unitBallVolume m * 2 ^ m * M_Y)
  have hc₁_pos : 0 < c₁ := mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.exp_pos _)) hvol_pos) (ENNReal.toReal_pos hY_pos.ne' (measure_ne_top _ _))
  refine ⟨c₁, hc₁_pos, c₂, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  let A : Set (Matrix (Fin n) (Fin 1) ℝ) :=
    {G | ∑ i : Fin m, (G (Fin.castLE hm i) 0) ^ 2 ≤ t ^ 2 * ∑ i : Fin n, (G i 0) ^ 2}
  let B : Set (EuclideanSpace ℝ (Fin m) × (Fin (n - m) → ℝ)) :=
    {p | ‖p.1‖ ^ 2 ≤ t ^ 2 * (‖p.1‖ ^ 2 + S p.2)}
  have hB_closed : IsClosed B := isClosed_le (by fun_prop) (by fun_prop)
  have hAB : A = Φ ⁻¹' B := by
    ext G; simp only [A, B, Set.mem_preimage, Set.mem_ofPred_eq, hsplit_sum G,
      EuclideanSpace.real_norm_sq_eq]; rfl
  change ENNReal.ofReal (c₁ * t ^ m) ≤ stdGaussianMatrixMeasure n 1 A ∧
    stdGaussianMatrixMeasure n 1 A ≤ ENNReal.ofReal (c₂ * t ^ m)
  rw [hAB, hΦ_mp.measure_preimage hB_closed.measurableSet.nullMeasurableSet]
  refine ⟨?_, ?_⟩
  · have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) t ×ˢ {y | 1 ≤ S y} ⊆ B := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hx2 : ‖x‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      exact hx2.trans (le_mul_of_one_le_right (sq_nonneg t)
        (by linarith [sq_nonneg ‖x‖, show 1 ≤ S y from hy]))
    calc ENNReal.ofReal (c₁ * t ^ m)
        = ENNReal.ofReal (((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-1 / 2) *
            EuclideanSpace.unitBallVolume m * t ^ m) * (γr {y | 1 ≤ S y}).toReal) := by
          congr 1; simp [c₁]; ring
      _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-1 / 2) *
            EuclideanSpace.unitBallVolume m * t ^ m) * γr {y | 1 ≤ S y} := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal (measure_ne_top γr {y | 1 ≤ S y})]
      _ ≤ γm (Metric.closedBall 0 t) * γr {y | 1 ≤ S y} := by
          gcongr; exact hγm_ge ht.1.le ht.2.le
      _ = (γm.prod γr) (Metric.closedBall 0 t ×ˢ {y | 1 ≤ S y}) := (Measure.prod_prod _ _).symm
      _ ≤ (γm.prod γr) B := measure_mono hsub
  · by_cases ht2 : t ≤ 1 / 2
    · rw [Measure.prod_apply_symm hB_closed.measurableSet]
      have hpoint : ∀ y, γm {x | (x, y) ∈ B} ≤ ENNReal.ofReal
          (EuclideanSpace.unitBallVolume m * 2 ^ m * t ^ m * Real.sqrt (S y) ^ m) := fun y ↦ by
        have hsuby : {x : EuclideanSpace ℝ (Fin m) | (x, y) ∈ B} ⊆
            Metric.closedBall 0 (2 * t * Real.sqrt (S y)) := fun x hx ↦ by
          have hxB : ‖x‖ ^ 2 ≤ t ^ 2 * (‖x‖ ^ 2 + S y) := hx
          have hx' : (1 - t ^ 2) * ‖x‖ ^ 2 ≤ t ^ 2 * S y := by linarith
          have ht4 : (1 / 4 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht0, ht2]
          have hsq : ‖x‖ ^ 2 ≤ (2 * t * Real.sqrt (S y)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (y j))]
            nlinarith [sq_nonneg ‖x‖]
          rw [Metric.mem_closedBall, dist_zero_right]
          exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
        refine (measure_mono hsuby).trans ((hγm_le (by positivity)).trans_eq ?_)
        congr 1; rw [mul_pow, mul_pow]; ring
      calc ∫⁻ y, γm {x | (x, y) ∈ B} ∂γr
          ≤ ∫⁻ y, ENNReal.ofReal (EuclideanSpace.unitBallVolume m * 2 ^ m * t ^ m *
              Real.sqrt (S y) ^ m) ∂γr := lintegral_mono hpoint
        _ = ENNReal.ofReal (EuclideanSpace.unitBallVolume m * 2 ^ m * t ^ m) *
              ∫⁻ y, ENNReal.ofReal (Real.sqrt (S y) ^ m) ∂γr := by
            rw [← lintegral_const_mul _ hY_meas.ennreal_ofReal]
            refine lintegral_congr fun y ↦ ?_
            rw [ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (EuclideanSpace.unitBallVolume m * 2 ^ m * M_Y * t ^ m) := by
            rw [hMY_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (c₂ * t ^ m) := ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht.1.le m))
    · push Not at ht2
      refine ((measure_mono (subset_univ _)).trans_eq measure_univ).trans
        (ENNReal.one_le_ofReal.mpr ?_)
      calc (1 : ℝ) = 1 ^ m := (one_pow m).symm
        _ ≤ (2 * t) ^ m := pow_le_pow_left₀ zero_le_one (by linarith) m
        _ = 2 ^ m * t ^ m := mul_pow 2 t m
        _ ≤ c₂ * t ^ m := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.1.le m)

/-- Equivalence between the Grassmannian projection kernel and the radial kernel. -/
theorem exists_bounds_grassmannKernel (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (r : ℝ), 0 < r → ∀ (x : EuclideanSpace ℝ (Fin n)),
      c₁ * radialKernel m r x ≤ grassmannKernel n m hmn.le r x ∧
        grassmannKernel n m hmn.le r x ≤ c₂ * radialKernel m r x := by
  obtain ⟨c₁', hc₁', c₂', hc₂', hcone⟩ := stdGaussianMatrixMeasure_cone_bounds hm1 hmn
  refine ⟨min 1 c₁', lt_min zero_lt_one hc₁', max 1 c₂',
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr x ↦ ?_⟩
  by_cases hxr : ‖x‖ ≤ r
  · rw [radialKernel_eq_one_of_norm_le m hxr, grassmannKernel_eq_one_of_norm_le hmn.le hxr,
      mul_one, mul_one]; exact ⟨min_le_left _ _, le_max_left _ _⟩
  · have hlt : r < ‖x‖ := lt_of_not_ge hxr
    have hnx : 0 < ‖x‖ := lt_trans hr hlt
    let t := r / ‖x‖
    have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hr hnx, (div_lt_one hnx).mpr hlt⟩
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
    have hpre : {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m | ‖P.1 x‖ ≤ r} =
        {P | ‖P.1 u‖ ≤ t} := by
      ext P; simp only [Set.mem_ofPred_eq, u, map_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), t, div_eq_inv_mul,
        mul_le_mul_iff_right₀ (inv_pos.mpr hnx)]
    have hgk : grassmannKernel n m hmn.le r x =
        (stdGaussianMatrixMeasure n 1).real
          {G | ∑ i : Fin m, (G (Fin.castLE hmn.le i) 0) ^ 2 ≤
            t ^ 2 * ∑ i : Fin n, (G i 0) ^ 2} := by
      rw [grassmannKernel_def, hpre, Measure.real, Measure.real,
        grassmannianMeasure_ball_eq_e0 hm1 hmn.le hu t,
        grassmannianMeasure_e0_eq_stdGaussian hm1 hmn.le ht.1.le]
    have hrk : radialKernel m r x = t ^ m := by rw [radialKernel_def]; simp [hxr, t]
    rw [hrk, hgk]
    obtain ⟨hlow, hup⟩ := hcone t ht
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg ht.1.le m)).trans
        ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hlow),
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mp hup).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht.1.le m))⟩

/-- Equivalence between convolutions with the Grassmannian and radial kernels
(Section 4, `main.tex:1076-1078`). -/
theorem exists_bounds_grassmannConv (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ],
      ∀ (r : ℝ), 0 < r → ∀ (x : EuclideanSpace ℝ (Fin n)),
        c₁ * radialConv μ m r x ≤ grassmannConv μ m hmn.le r x ∧
          grassmannConv μ m hmn.le r x ≤ c₂ * radialConv μ m r x := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hk⟩ := exists_bounds_grassmannKernel n m hm1 hmn
  refine ⟨c₁, hc₁, c₂, hc₂, fun μ _ r hr x ↦ ?_⟩
  rw [grassmannConv_def, radialConv_def, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono ((integrable_radialKernel_sub μ m hr.le x).const_mul c₁)
      (integrable_grassmannKernel_sub μ m hmn.le r x) (fun y ↦ (hk r hr (x - y)).1),
    integral_mono (integrable_grassmannKernel_sub μ m hmn.le r x)
      ((integrable_radialKernel_sub μ m hr.le x).const_mul c₂) (fun y ↦ (hk r hr (x - y)).2)⟩

end KernelEquivalence

end Papers.arxiv_1806_04636

end
