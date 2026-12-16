/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Papers.arxiv_1810_11158.AffineComplexity

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Distribution Dimensionality Gap and Lower Bounds (Section 2.2 & Appendix A.3)

This module formalizes the geometric lower bounds from Section 2.2 and Appendix A.3 of
`arXiv:1810.11158v1`:

- **Lemma A.3 (`cylinderlemma`)**: for any measurable `B ⊆ B_0(x_0, l) ⊆ ℝ^d` and any affine
  subspace `S ⊆ ℝ^d` of dimension at most `n < d`,
  `W(U_B, S) ≥ ((d - n) / (d - n + 1)) *`
  `(Γ((d-n)/2+1) Γ(n/2+1) / π^(d/2) * l^(-n) * m(B))^(1/(d-n))`.
- **Theorem 2.3 (`distributiondimensionalitygap`)**: for any piecewise affine `f : ℝ^n → ℝ^d`
  (`n < d`) with `N_A` pieces and any distribution `P` on `ℝ^n`,
  `W(U_B, f # P) ≥ k_{n,d} * (l^(-n) * m(B) / N_A)^(1/(d - n))`.
- **Theorem 2.4 (`nlderrorlowerbound`)**: combining Lemma 2.1 and Theorem 2.3 on `[0, 1]^d` yields
  `W(f # U([0, 1]^n), U([0, 1]^d)) ≥ k'_{n,d} * (e * N / (n * L) + e)^(-(n * L)/(d - n))`.
-/

public section

noncomputable section

open MeasureTheory Set Finset Real Metric Module
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_1810_11158

/-! ### 1. Volume of Euclidean Balls and the Cone-Volume Integral Trick -/

/-- The unit ball volume constant `ω_k = π^{k/2} / Γ(k/2 + 1)` in `ℝ^k`. -/
def unitBallVol (k : ℕ) : ℝ :=
  Real.pi ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2 + 1)

lemma unitBallVol_pos (k : ℕ) : 0 < unitBallVol k := by
  unfold unitBallVol
  refine div_pos (Real.rpow_pos_of_pos Real.pi_pos _) ?_
  exact Real.Gamma_pos_of_pos (by positivity)

lemma unitBallVol_zero : unitBallVol 0 = 1 := by
  simp [unitBallVol, Real.Gamma_one]

lemma sqrt_pi_pow_eq_pi_rpow (k : ℕ) :
    Real.sqrt Real.pi ^ k = Real.pi ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  ring_nf

lemma volume_closedBall_fin {k : ℕ} (hk : 0 < k) (x : EuclideanSpace ℝ (Fin k))
    {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (unitBallVol k * r ^ k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, sqrt_pi_pow_eq_pi_rpow,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr k), mul_comm]
  rfl

/-- **Cone-volume integral trick** (Appendix A.3, Eq. (A.6)):
for `k ≥ 1` and `r ≥ 0`,
`∫⁻ x in closedBall 0 r, ‖x‖ₑ = (k / (k + 1)) * r * vol(closedBall 0 r)`. -/
theorem lintegral_enorm_closedBall {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r, ‖x‖ₑ =
      ENNReal.ofReal (((k : ℝ) / ((k : ℝ) + 1)) * r * (unitBallVol k * r ^ k)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [show k ≠ 0 by omega]
  -- Layer-cake: `‖x‖ₑ = ∫⁻ t in Ioo 0 r, (if t < ‖x‖ then 1 else 0)` for `x ∈ closedBall 0 r`
  have hlayer : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r,
      ‖x‖ₑ = ∫⁻ t in Set.Ioo (0 : ℝ) r,
        Set.indicator {t : ℝ | t < ‖x‖} (fun _ ↦ (1 : ℝ≥0∞)) t := by
    intro x hx
    have hnorm_le : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hmeas_lt : MeasurableSet {t : ℝ | t < ‖x‖} :=
      measurableSet_lt measurable_id measurable_const
    have h1 : (∫⁻ t in Set.Ioo (0 : ℝ) r,
        Set.indicator {t : ℝ | t < ‖x‖} (fun _ ↦ (1 : ℝ≥0∞)) t) =
        ∫⁻ _ in {t : ℝ | t < ‖x‖}, (1 : ℝ≥0∞) ∂(volume.restrict (Set.Ioo (0 : ℝ) r)) :=
      lintegral_indicator hmeas_lt _
    rw [h1]
    simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
    rw [Measure.restrict_apply hmeas_lt]
    have hinter : {t : ℝ | t < ‖x‖} ∩ Set.Ioo (0 : ℝ) r = Set.Ioo (0 : ℝ) ‖x‖ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · intro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · intro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans_le hnorm_le⟩
    rw [hinter, Real.volume_Ioo, sub_zero, ← edist_zero_right, edist_dist, dist_zero_right]
  -- Swap integrals via Tonelli
  have hmeas_ind : Measurable (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦
      Set.indicator {q : EuclideanSpace ℝ (Fin k) × ℝ | q.2 < ‖q.1‖} (fun _ ↦ (1 : ℝ≥0∞)) p) :=
    measurable_const.indicator
      (measurableSet_lt measurable_snd (continuous_norm.measurable.comp measurable_fst))
  have hswap :
      ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r, ‖x‖ₑ =
      ∫⁻ t in Set.Ioo (0 : ℝ) r,
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r) -
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) t)) := by
    calc ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r, ‖x‖ₑ
        = ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r,
            ∫⁻ t in Set.Ioo (0 : ℝ) r,
              Set.indicator {q : EuclideanSpace ℝ (Fin k) × ℝ | q.2 < ‖q.1‖}
                (fun _ ↦ (1 : ℝ≥0∞)) (x, t) := by
          refine setLIntegral_congr_fun measurableSet_closedBall fun x hx ↦ ?_
          rw [hlayer x hx]
          refine lintegral_congr fun t ↦ ?_
          by_cases h : t < ‖x‖ <;> simp [Set.indicator, h]
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) r,
            ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r,
              Set.indicator {q : EuclideanSpace ℝ (Fin k) × ℝ | q.2 < ‖q.1‖}
                (fun _ ↦ (1 : ℝ≥0∞)) (x, t) :=
          lintegral_lintegral_swap hmeas_ind.aemeasurable
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) r,
            (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r) -
              volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) t)) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have hset : (fun x : EuclideanSpace ℝ (Fin k) ↦
              Set.indicator {q : EuclideanSpace ℝ (Fin k) × ℝ | q.2 < ‖q.1‖}
                (fun _ ↦ (1 : ℝ≥0∞)) (x, t)) =
              Set.indicator {x | t < ‖x‖} (fun _ ↦ 1) := by
            funext x; by_cases h : t < ‖x‖ <;> simp [Set.indicator, h]
          rw [hset,
            lintegral_indicator (measurableSet_lt measurable_const continuous_norm.measurable)]
          simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
          rw [Measure.restrict_apply (measurableSet_lt measurable_const continuous_norm.measurable)]
          have hdiff : {x : EuclideanSpace ℝ (Fin k) | t < ‖x‖} ∩ Metric.closedBall 0 r =
              Metric.closedBall 0 r \ Metric.closedBall 0 t := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
              Set.mem_sdiff, not_le]
            tauto
          rw [hdiff, measure_sdiff (Metric.closedBall_subset_closedBall ht.2.le)
            measurableSet_closedBall.nullMeasurableSet
            (by rw [volume_closedBall_fin hk 0 ht.1.le]; exact ENNReal.ofReal_ne_top)]
  rw [hswap]
  have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) r,
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r) -
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) t) =
      ENNReal.ofReal (unitBallVol k * (r ^ k - t ^ k)) := by
    intro t ht
    rw [volume_closedBall_fin hk 0 hr, volume_closedBall_fin hk 0 ht.1.le,
      ← ENNReal.ofReal_sub _ (mul_nonneg (unitBallVol_pos k).le (pow_nonneg ht.1.le k))]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
  have hcont : ContinuousOn (fun t : ℝ ↦ unitBallVol k * (r ^ k - t ^ k)) (Set.Icc 0 r) :=
    (continuous_const.mul (continuous_const.sub (continuous_pow k))).continuousOn
  have hnn : ∀ t ∈ Set.Ioo (0 : ℝ) r, 0 ≤ unitBallVol k * (r ^ k - t ^ k) := fun t ht ↦
    mul_nonneg (unitBallVol_pos k).le
      (sub_nonneg.mpr (pow_le_pow_left₀ ht.1.le ht.2.le k))
  have hint_eq : ∫⁻ t in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (unitBallVol k * (r ^ k - t ^ k)) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..r, unitBallVol k * (r ^ k - t ^ k)) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioo).mono hnn)]
    congr 1
    rw [intervalIntegral.integral_of_le hr, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hint_eq]
  congr 1
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow k).intervalIntegrable 0 r),
    intervalIntegral.integral_const, smul_eq_mul, integral_pow]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-! ### 2. Lemma A.3 (`cylinderlemma`): Distance from a Bounded Set to an Affine Subspace -/

/-- Orthogonal splitting equivalence `ℝ^d ≃ₗᵢ ℝ^n × ℝ^{d-n}` adapted to a submodule `V` of
dimension `n ≤ d`. -/
private lemma exists_orthSplit_equiv {d n : ℕ} (hnd : n ≤ d)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V = n) :
    ∃ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + (d - n))),
      ∀ x : EuclideanSpace ℝ (Fin d),
        x ∈ V ↔ ∀ j : Fin (d - n), e x (finSumFinEquiv (Sum.inr j)) = 0 := by
  have hVperp : Module.finrank ℝ (Vᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = d - n := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V
    rw [finrank_euclideanSpace_fin, hV] at hsum
    omega
  let b1 : OrthonormalBasis (Fin n) ℝ V := stdOrthonormalBasis ℝ V |>.reindex (finCongr hV)
  let b2 : OrthonormalBasis (Fin (d - n)) ℝ (Vᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
    stdOrthonormalBasis ℝ Vᗮ |>.reindex (finCongr hVperp)
  -- Assemble the combined orthonormal family indexed by `Fin (n + (d - n))`
  let v : Fin (n + (d - n)) → EuclideanSpace ℝ (Fin d) := fun idx ↦
    match finSumFinEquiv.symm idx with
    | Sum.inl i => (b1 i : EuclideanSpace ℝ (Fin d))
    | Sum.inr j => (b2 j : EuclideanSpace ℝ (Fin d))
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro a b
    dsimp only [v]
    cases ha : finSumFinEquiv.symm a with
    | inl i =>
      cases hb : finSumFinEquiv.symm b with
      | inl i' =>
        have h1 : ⟪(b1 i : EuclideanSpace ℝ (Fin d)), (b1 i' : EuclideanSpace ℝ (Fin d))⟫ =
            if i = i' then 1 else 0 := by
          simpa using (orthonormal_iff_ite.mp b1.orthonormal) i i'
        rw [h1]
        have hiff : a = b ↔ i = i' := by
          constructor
          · intro h; subst h; rw [ha] at hb; exact Sum.inl.inj hb
          · intro h; subst h; exact finSumFinEquiv.symm.injective (ha.trans hb.symm)
        simp [hiff]
      | inr j' =>
        have hne : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
        simp only [hne, ↓reduceIte]
        exact Submodule.inner_right_of_mem_orthogonal (b1 i).2 (b2 j').2
    | inr j =>
      cases hb : finSumFinEquiv.symm b with
      | inl i' =>
        have hne : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
        simp only [hne, ↓reduceIte]
        exact Submodule.inner_left_of_mem_orthogonal (b1 i').2 (b2 j).2
      | inr j' =>
        have h1 : ⟪(b2 j : EuclideanSpace ℝ (Fin d)), (b2 j' : EuclideanSpace ℝ (Fin d))⟫ =
            if j = j' then 1 else 0 := by
          simpa using (orthonormal_iff_ite.mp b2.orthonormal) j j'
        rw [h1]
        have hiff : a = b ↔ j = j' := by
          constructor
          · intro h; subst h; rw [ha] at hb; exact Sum.inr.inj hb
          · intro h; subst h; exact finSumFinEquiv.symm.injective (ha.trans hb.symm)
        simp [hiff]
  have hcard : Fintype.card (Fin (n + (d - n))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]; omega
  let ob : OrthonormalBasis (Fin (n + (d - n))) ℝ (EuclideanSpace ℝ (Fin d)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hv_orth (by
      have hli := hv_orth.linearIndependent
      have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hli, hcard])
      rw [hspan, Submodule.top_orthogonal_eq_bot])
  refine ⟨ob.repr, fun x ↦ ?_⟩
  -- `ob.repr x idx = ⟪v idx, x⟫`
  have hrepr : ∀ idx, ob.repr x idx = ⟪v idx, x⟫ := fun idx ↦ by
    simpa [ob] using ob.repr_apply_apply x idx
  constructor
  · intro hx j
    rw [hrepr]
    dsimp only [v]
    rw [Equiv.symm_apply_apply]
    exact Submodule.inner_left_of_mem_orthogonal hx (b2 j).2
  · intro hzero
    -- Since `x ⊥ b2 j` for all `j`, `x ∈ (Vᗮ)ᗮ = V`
    have hx_orth : x ∈ (Vᗮ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hy_expand : (⟨y, hy⟩ : Vᗮ) = ∑ j : Fin (d - n), ⟪b2 j, ⟨y, hy⟩⟫ • b2 j := by
        simpa [b2.repr_apply_apply] using (b2.sum_repr ⟨y, hy⟩).symm
      have hy_val : y = ∑ j : Fin (d - n), ⟪(b2 j : EuclideanSpace ℝ (Fin d)), y⟫ •
          (b2 j : EuclideanSpace ℝ (Fin d)) := by
        simpa using congrArg Subtype.val hy_expand
      rw [hy_val, sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_left]
      have hj := hzero j
      rw [hrepr] at hj
      dsimp only [v] at hj
      rw [Equiv.symm_apply_apply] at hj
      rw [hj, mul_zero]
    rwa [Submodule.orthogonal_orthogonal] at hx_orth

/-- Any submodule of dimension `≤ n ≤ d` in `EuclideanSpace ℝ (Fin d)` is contained in a submodule
of dimension exactly `n`. -/
private lemma exists_sup_submodule_finrank {d n : ℕ} (hnd : n ≤ d)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hW : Module.finrank ℝ W ≤ n) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin d)), W ≤ V ∧ Module.finrank ℝ V = n := by
  set k : ℕ := n - Module.finrank ℝ W
  have hrem : k ≤ Module.finrank ℝ (Wᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  let b := stdOrthonormalBasis ℝ (Wᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
  let idx : Fin k → Fin (Module.finrank ℝ (Wᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))) :=
    fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hrem⟩
  have hidx_inj : Function.Injective idx := fun i j h ↦
    Fin.ext (by simpa [idx] using congrArg Fin.val h)
  let f : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ (b (idx i) : EuclideanSpace ℝ (Fin d))
  let U' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range f)
  have hU'_le : U' ≤ Wᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (idx i)).2
  have hU'_dim : Module.finrank ℝ U' = k := by
    have hf_li : LinearIndependent ℝ f :=
      (b.orthonormal.linearIndependent.comp idx hidx_inj).map' Wᗮ.subtype Wᗮ.ker_subtype
    rw [finrank_span_eq_card hf_li, Fintype.card_fin]
  refine ⟨W ⊔ U', le_sup_left, ?_⟩
  have hdisj : Disjoint W U' := Submodule.disjoint_def.mpr fun x hxW hxU ↦
    inner_self_eq_zero.mp (Submodule.inner_left_of_mem_orthogonal hxW (hU'_le hxU))
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq W U'
  rw [hdisj.eq_bot, finrank_bot, add_zero, hU'_dim] at hadd
  omega

/-- Coordinate-splitting measurable equivalence between `EuclideanSpace ℝ (Fin (n + m))` and
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`, preserving Lebesgue measure. -/
private def splitEuclidEquiv (n m : ℕ) :
    EuclideanSpace ℝ (Fin (n + m)) ≃ᵐ
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (MeasurableEquiv.toLp 2 (Fin (n + m) → ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv.symm).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ ℝ)).trans
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).prodCongr
          (MeasurableEquiv.toLp 2 (Fin m → ℝ)))))

private lemma volume_preserving_splitEuclidEquiv (n m : ℕ) :
    MeasurePreserving (splitEuclidEquiv n m) volume (volume.prod volume) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + m))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (@finSumFinEquiv n m).symm)
      volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (@finSumFinEquiv n m).symm
  have h3 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ ℝ))
      volume (volume.prod volume) :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ ℝ)
  have h4 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).prodCongr
        (MeasurableEquiv.toLp 2 (Fin m → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm.prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  exact h4.comp (h3.comp (h2.comp h1))

private lemma splitEuclidEquiv_apply (n m : ℕ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    (splitEuclidEquiv n m x).1 =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ x (finSumFinEquiv (Sum.inl i))) ∧
    (splitEuclidEquiv n m x).2 =
      (EuclideanSpace.equiv (Fin m) ℝ).symm (fun j ↦ x (finSumFinEquiv (Sum.inr j))) := by
  constructor <;> (ext idx; simp [splitEuclidEquiv, MeasurableEquiv.piCongrLeft,
    MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.prodCongr, MeasurableEquiv.toLp,
    Equiv.piCongrLeft, Equiv.sumPiEquivProdPi]; rfl)

private lemma norm_splitEuclidEquiv_fst_le (n m : ℕ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    ‖(splitEuclidEquiv n m x).1‖ ≤ ‖x‖ := by
  rw [(splitEuclidEquiv_apply n m x).1, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Lemma A.3 (`cylinderlemma`)** in unnormalized integral form (valid even when `volume B = 0`):
for `B ⊆ closedBall x₀ l ⊆ ℝ^d` (`l > 0`) measurable and `S` a nonempty affine subspace of
dimension `≤ n < d`,
`∫⁻ x in B, infEDist x S ≥ ENNReal.ofReal (c * l^(-n/(d-n)) * (volume B).toReal^(1 + 1/(d-n)))`. -/
theorem cylinderlemma_lintegral {d n : ℕ} (hnd : n < d)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_meas : MeasurableSet B)
    {x₀ : EuclideanSpace ℝ (Fin d)} {l : ℝ} (hl : 0 < l)
    (hB_sub : B ⊆ Metric.closedBall x₀ l)
    (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hS_ne : (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hS_dim : Module.finrank ℝ S.direction ≤ n) :
    ENNReal.ofReal
      (((d - n : ℕ) : ℝ) / (((d - n : ℕ) : ℝ) + 1) *
        (Real.Gamma (((d - n : ℕ) : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
          Real.pi ^ ((d : ℝ) / 2) * l ^ (-(n : ℤ)) * (volume B).toReal) ^
            (1 / ((d - n : ℕ) : ℝ)) * (volume B).toReal) ≤
      ∫⁻ x in B, Metric.infEDist x (S : Set (EuclideanSpace ℝ (Fin d))) := by
  set m : ℕ := d - n
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hB_fin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top
      (by rw [volume_closedBall_fin (by omega) x₀ hl.le]; exact ENNReal.ofReal_ne_top)
      (measure_mono hB_sub)
  by_cases hB0 : volume B = 0
  · rw [hB0, ENNReal.toReal_zero, mul_zero, ENNReal.ofReal_zero]; exact bot_le
  have hvol_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB0 hB_fin
  -- Enlarge `S.direction` to an `n`-dimensional submodule `V` and shift `S` by `p ∈ S`
  obtain ⟨p, hpS⟩ := hS_ne
  obtain ⟨V, hSV, hV_dim⟩ := exists_sup_submodule_finrank hnd.le S.direction hS_dim
  let S' : Set (EuclideanSpace ℝ (Fin d)) := (fun v ↦ v + p) '' (V : Set _)
  have hS_sub_S' : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ S' := by
    intro y hy
    refine ⟨y -ᵥ p, hSV (AffineSubspace.vsub_mem_direction hy hpS), ?_⟩
    simp [vsub_eq_sub]
  -- `infEDist x S' ≤ infEDist x S`
  have hinf_anti : ∀ x, Metric.infEDist x S' ≤ Metric.infEDist x (S : Set _) := fun x ↦
    Metric.infEDist_anti hS_sub_S'
  -- Build the volume-preserving isometry `e : ℝ^d ≃ₗᵢ ℝ^{n + m}` adapted to `V`
  obtain ⟨e, heV⟩ := exists_orthSplit_equiv hnd.le V hV_dim
  let T : EuclideanSpace ℝ (Fin d) ≃ᵐ
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    (MeasurableEquiv.addRight (-p)).trans
      (e.toHomeomorph.toMeasurableEquiv.trans (splitEuclidEquiv n m))
  have hT_pres : MeasurePreserving T volume (volume.prod volume) := by
    have h1 : MeasurePreserving (MeasurableEquiv.addRight (-p)) volume volume :=
      MeasureTheory.measurePreserving_add_right volume (-p)
    have h2 : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
      e.measurePreserving
    exact (volume_preserving_splitEuclidEquiv n m).comp (h2.comp h1)
  -- For every `x`, `infEDist x S' = ‖(T x).2‖ₑ`
  have hinf_eq : ∀ x : EuclideanSpace ℝ (Fin d), Metric.infEDist x S' = ‖(T x).2‖ₑ := by
    intro x
    have hdist_eq : Metric.infDist x S' = ‖(T x).2‖ := by
      have hT_x : T x = splitEuclidEquiv n m (e (x - p)) := by
        simp [T, sub_eq_add_neg]
      apply le_antisymm
      · -- Witness `y = p + e.symm (proj_V (e (x - p))) ∈ S'`
        let u := (splitEuclidEquiv n m (e (x - p))).1
        let y_vec : EuclideanSpace ℝ (Fin (n + m)) :=
          (splitEuclidEquiv n m).symm (u, 0)
        have hy_V : e.symm y_vec ∈ V := by
          rw [heV]
          intro j
          have happly := (splitEuclidEquiv_apply n m y_vec).2
          have hy2 : (splitEuclidEquiv n m y_vec).2 = 0 := by simp [y_vec]
          rw [hy2] at happly
          have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z j) happly
          simpa using h0.symm
        have hy_mem : e.symm y_vec + p ∈ S' := ⟨e.symm y_vec, hy_V, rfl⟩
        calc Metric.infDist x S' ≤ dist x (e.symm y_vec + p) :=
              Metric.infDist_le_dist_of_mem hy_mem
          _ = ‖(x - p) - e.symm y_vec‖ := by rw [dist_eq_norm]; congr 1; abel
          _ = ‖e (x - p) - y_vec‖ := by rw [← e.norm_map, map_sub, e.apply_symm_apply]
          _ = ‖(T x).2‖ := by
              rw [hT_x, EuclideanSpace.norm_eq, (splitEuclidEquiv_apply n m (e (x - p))).2,
                EuclideanSpace.norm_eq]
              congr 1
              rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
              have hleft : ∑ i : Fin n, ‖(e (x - p) - y_vec) (finSumFinEquiv (Sum.inl i))‖ ^ 2 =
                  0 := by
                refine Finset.sum_eq_zero fun i _ ↦ ?_
                have h1 := (splitEuclidEquiv_apply n m y_vec).1
                have hy1 : (splitEuclidEquiv n m y_vec).1 = u := by simp [y_vec]
                rw [hy1] at h1
                have hu_i := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h1
                have hu_i' := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
                  (splitEuclidEquiv_apply n m (e (x - p))).1
                have heq : y_vec (finSumFinEquiv (Sum.inl i)) =
                    e (x - p) (finSumFinEquiv (Sum.inl i)) := by
                  simpa [u] using hu_i.symm.trans hu_i'
                rw [PiLp.sub_apply, heq, sub_self, norm_zero, zero_pow two_ne_zero]
              have hright : ∑ j : Fin m, ‖(e (x - p) - y_vec) (finSumFinEquiv (Sum.inr j))‖ ^ 2 =
                  ∑ j : Fin m, ‖e (x - p) (finSumFinEquiv (Sum.inr j))‖ ^ 2 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have h2 := (splitEuclidEquiv_apply n m y_vec).2
                have hy2 : (splitEuclidEquiv n m y_vec).2 = 0 := by simp [y_vec]
                rw [hy2] at h2
                have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z j) h2
                have hy0 : y_vec (finSumFinEquiv (Sum.inr j)) = 0 := by simpa using h0.symm
                rw [PiLp.sub_apply, hy0, sub_zero]
              rw [hleft, zero_add, hright]
              simp
      · -- Lower bound for every `y ∈ S'`
        have hS'_ne : S'.Nonempty := ⟨p, ⟨0, V.zero_mem, zero_add p⟩⟩
        rw [Metric.le_infDist hS'_ne]
        rintro _ ⟨v, hvV, rfl⟩
        rw [dist_eq_norm, show x - (v + p) = (x - p) - v by abel, ← e.norm_map, map_sub]
        have hv_zero : ∀ j : Fin m, e v (finSumFinEquiv (Sum.inr j)) = 0 := (heV v).mp hvV
        rw [hT_x, (splitEuclidEquiv_apply n m (e (x - p))).2,
          EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        apply Real.sqrt_le_sqrt
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [PiLp.sub_apply, hv_zero j, sub_zero]
        rfl
    have hS'_ne : S'.Nonempty := ⟨p, ⟨0, V.zero_mem, zero_add p⟩⟩
    rw [← ofReal_infDist_eq_infEDist hS'_ne, hdist_eq, ← edist_zero_right, edist_dist,
      dist_zero_right]
  -- Push `B` forward along `T` into `ℝ^n × ℝ^m`
  let B' : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) := T '' B
  have hB'_meas : MeasurableSet B' := T.measurableSet_image.mpr hB_meas
  have hB'_vol : (volume.prod volume) B' = volume B := by
    have hpre : T ⁻¹' B' = B := T.preimage_image B
    rw [← hpre]
    exact (hT_pres.measure_preimage hB'_meas.nullMeasurableSet).symm
  -- Projection bound: `B' ⊆ closedBall u₀ l ×ˢ univ` where `u₀ = (T x₀).1`
  let u₀ : EuclideanSpace ℝ (Fin n) := (T x₀).1
  let R₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall u₀ l
  have hB'_proj : ∀ q ∈ B', q.1 ∈ R₁ := by
    rintro q ⟨x, hxB, rfl⟩
    have hx_dist : ‖x - x₀‖ ≤ l := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hB_sub hxB
    have hdiff : (T x).1 - u₀ = (splitEuclidEquiv n m (e (x - x₀))).1 := by
      ext i
      have hTx : T x = splitEuclidEquiv n m (e (x + -p)) := rfl
      have hTx0 : u₀ = (splitEuclidEquiv n m (e (x₀ + -p))).1 := rfl
      rw [PiLp.sub_apply, hTx, hTx0, (splitEuclidEquiv_apply n m _).1,
        (splitEuclidEquiv_apply n m _).1, (splitEuclidEquiv_apply n m _).1]
      have hlin : e (x + -p) - e (x₀ + -p) = e (x - x₀) := by
        rw [← map_sub]; congr 1; abel
      exact congrArg (fun z : EuclideanSpace ℝ (Fin (n + m)) ↦
        z (finSumFinEquiv (Sum.inl i))) hlin
    rw [Metric.mem_closedBall, dist_eq_norm, hdiff]
    calc ‖(splitEuclidEquiv n m (e (x - x₀))).1‖
        ≤ ‖e (x - x₀)‖ := norm_splitEuclidEquiv_fst_le n m _
      _ = ‖x - x₀‖ := e.norm_map _
      _ ≤ l := hx_dist
  -- Volume of `R₁`: `unitBallVol n * l ^ n` (also valid for `n = 0`, where `R₁ = univ`, vol = 1!)
  have hR₁_vol : volume R₁ = ENNReal.ofReal (unitBallVol n * l ^ n) := by
    cases n with
    | zero =>
      have huniq : R₁ = Set.univ := by
        ext z
        simp only [R₁, Metric.mem_closedBall, Set.mem_univ, iff_true]
        rw [Subsingleton.elim z u₀, dist_self]; exact hl.le
      rw [huniq, unitBallVol_zero, pow_zero, mul_one, ENNReal.ofReal_one]
      have hpres := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)
      have hpre : (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).symm ⁻¹' Set.univ = Set.univ := rfl
      rw [← hpre, hpres.measure_preimage MeasurableSet.univ.nullMeasurableSet]
      change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]
      simp
    | succ n' =>
      exact volume_closedBall_fin (Nat.succ_pos n') u₀ hl.le
  have hR₁_pos : 0 < unitBallVol n * l ^ n := mul_pos (unitBallVol_pos n) (pow_pos hl n)
  -- Choose `r > 0` so that `vol(R₁) * vol(closedBall 0 r) = volume B`
  set r : ℝ := ((volume B).toReal / (unitBallVol n * l ^ n * unitBallVol m)) ^ (1 / (m : ℝ))
  have hr_pos : 0 < r :=
    Real.rpow_pos_of_pos (div_pos hvol_pos (mul_pos hR₁_pos (unitBallVol_pos m))) _
  have hr_pow : r ^ m = (volume B).toReal / (unitBallVol n * l ^ n * unitBallVol m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hvol_pos.le
      (mul_pos hR₁_pos (unitBallVol_pos m)).le)]
    rw [one_div_mul_cancel hm_rpos.ne', Real.rpow_one]
  let R₂ : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 r
  let Rstar : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) := R₁ ×ˢ R₂
  have hR₂_vol : volume R₂ = ENNReal.ofReal (unitBallVol m * r ^ m) :=
    volume_closedBall_fin hm_pos 0 hr_pos.le
  have hRstar_meas : MeasurableSet Rstar :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have hRstar_vol : (volume.prod volume) Rstar = volume B := by
    rw [Measure.prod_prod, hR₁_vol, hR₂_vol,
      ← ENNReal.ofReal_mul hR₁_pos.le, hr_pow]
    have hmul : unitBallVol n * l ^ n *
        (unitBallVol m * ((volume B).toReal / (unitBallVol n * l ^ n * unitBallVol m))) =
        (volume B).toReal := by
      have h1a : unitBallVol n ≠ 0 := (unitBallVol_pos n).ne'
      have h1b : l ^ n ≠ 0 := (pow_pos hl n).ne'
      have h2 : unitBallVol m ≠ 0 := (unitBallVol_pos m).ne'
      field_simp
    rw [hmul, ENNReal.ofReal_toReal hB_fin]
  -- Measure swap: `vol(B' \ Rstar) = vol(Rstar \ B')`
  have hdiff_eq : (volume.prod volume) (B' \ Rstar) = (volume.prod volume) (Rstar \ B') := by
    have hinter_fin : (volume.prod volume) (B' ∩ Rstar) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rwa [hB'_vol]) (measure_mono Set.inter_subset_left)
    have h1 := measure_inter_add_sdiff (μ := volume.prod volume) B' hRstar_meas
    have h2 := measure_inter_add_sdiff (μ := volume.prod volume) Rstar hB'_meas
    rw [Set.inter_comm] at h2
    rw [hB'_vol] at h1
    rw [hRstar_vol] at h2
    exact (ENNReal.add_right_inj hinter_fin).mp (h1.trans h2.symm)
  -- Compare `∫⁻_{B'} ‖q.2‖ₑ ≥ ∫⁻_{Rstar} ‖q.2‖ₑ`
  have hcomp : ∫⁻ q in Rstar, ‖q.2‖ₑ ∂(volume.prod volume) ≤
      ∫⁻ q in B', ‖q.2‖ₑ ∂(volume.prod volume) := by
    have hdisj1 : Disjoint (B' ∩ Rstar) (B' \ Rstar) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ hy.2 hx.2
    have hdisj2 : Disjoint (Rstar ∩ B') (Rstar \ B') :=
      Set.disjoint_left.mpr fun _ hx hy ↦ hy.2 hx.2
    have hsplit_B' : ∫⁻ q in B', ‖q.2‖ₑ ∂(volume.prod volume) =
        (∫⁻ q in B' ∩ Rstar, ‖q.2‖ₑ ∂(volume.prod volume)) +
        (∫⁻ q in B' \ Rstar, ‖q.2‖ₑ ∂(volume.prod volume)) := by
      rw [← lintegral_add_measure, ← Measure.restrict_union hdisj1 (hB'_meas.diff hRstar_meas),
        Set.inter_union_sdiff]
    have hsplit_R : ∫⁻ q in Rstar, ‖q.2‖ₑ ∂(volume.prod volume) =
        (∫⁻ q in B' ∩ Rstar, ‖q.2‖ₑ ∂(volume.prod volume)) +
        (∫⁻ q in Rstar \ B', ‖q.2‖ₑ ∂(volume.prod volume)) := by
      rw [Set.inter_comm, ← lintegral_add_measure,
        ← Measure.restrict_union hdisj2 (hRstar_meas.diff hB'_meas), Set.inter_union_sdiff]
    rw [hsplit_B', hsplit_R]
    have hhi : ∫⁻ q in Rstar \ B', ‖q.2‖ₑ ∂(volume.prod volume) ≤
        ENNReal.ofReal r * (volume.prod volume) (Rstar \ B') := by
      calc ∫⁻ q in Rstar \ B', ‖q.2‖ₑ ∂(volume.prod volume)
          ≤ ∫⁻ _ in Rstar \ B', ENNReal.ofReal r ∂(volume.prod volume) := by
            refine setLIntegral_mono' (hRstar_meas.diff hB'_meas) fun q hq ↦ ?_
            have hq2 : ‖q.2‖ ≤ r := by
              simpa [R₂, Metric.mem_closedBall, dist_zero_right] using hq.1.2
            rw [← edist_zero_right, edist_dist, dist_zero_right]
            exact ENNReal.ofReal_le_ofReal hq2
        _ = ENNReal.ofReal r * (volume.prod volume) (Rstar \ B') := by
            rw [setLIntegral_const]
    have hlo : ENNReal.ofReal r * (volume.prod volume) (B' \ Rstar) ≤
        ∫⁻ q in B' \ Rstar, ‖q.2‖ₑ ∂(volume.prod volume) := by
      calc ENNReal.ofReal r * (volume.prod volume) (B' \ Rstar)
          = ∫⁻ _ in B' \ Rstar, ENNReal.ofReal r ∂(volume.prod volume) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ q in B' \ Rstar, ‖q.2‖ₑ ∂(volume.prod volume) := by
            refine setLIntegral_mono' (hB'_meas.diff hRstar_meas) fun q hq ↦ ?_
            have hq1 : q.1 ∈ R₁ := hB'_proj q hq.1
            have hq2 : ¬ q.2 ∈ R₂ := fun h2 ↦ hq.2 ⟨hq1, h2⟩
            have hgt : r < ‖q.2‖ := by
              simpa [R₂, Metric.mem_closedBall, dist_zero_right] using hq2
            rw [← edist_zero_right, edist_dist, dist_zero_right]
            exact ENNReal.ofReal_le_ofReal hgt.le
    exact add_le_add le_rfl (hhi.trans (hdiff_eq ▸ hlo))
  -- Evaluate `∫⁻_{Rstar} ‖q.2‖ₑ` by Fubini + `lintegral_enorm_closedBall`
  have hRstar_eval : ∫⁻ q in Rstar, ‖q.2‖ₑ ∂(volume.prod volume) =
      ENNReal.ofReal (((m : ℝ) / ((m : ℝ) + 1)) * r * (volume B).toReal) := by
    have hprod_eq : (volume.prod volume).restrict Rstar =
        (volume.restrict R₁).prod (volume.restrict R₂) :=
      (Measure.prod_restrict R₁ R₂).symm
    rw [hprod_eq, lintegral_prod _ continuous_snd.eNorm.measurable.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, hR₁_vol, R₂,
      lintegral_enorm_closedBall hm_pos hr_pos.le]
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) hr_pos.le)
      (mul_nonneg (unitBallVol_pos m).le (pow_nonneg hr_pos.le m)))]
    congr 1
    rw [hr_pow]
    have h1a : unitBallVol n ≠ 0 := (unitBallVol_pos n).ne'
    have h1b : l ^ n ≠ 0 := (pow_pos hl n).ne'
    have h2 : unitBallVol m ≠ 0 := (unitBallVol_pos m).ne'
    field_simp
  -- Relate `∫⁻_{B'} ‖q.2‖ₑ` back to `∫⁻_B infEDist x S'`
  have hchange : ∫⁻ q in B', ‖q.2‖ₑ ∂(volume.prod volume) =
      ∫⁻ x in B, Metric.infEDist x S' := by
    have hmap : (volume.restrict B).map T = (volume.prod volume).restrict B' := by
      have hpres_B : MeasurePreserving T (volume.restrict B)
          ((volume.prod volume).restrict B') := by
        have hpre : T ⁻¹' B' = B := T.preimage_image B
        rw [← hpre]
        exact hT_pres.restrict_preimage hB'_meas
      exact hpres_B.map_eq
    rw [← hmap, lintegral_map continuous_snd.eNorm.measurable T.measurable]
    exact lintegral_congr fun x ↦ (hinf_eq x).symm
  -- Identify `r` with the Gamma/pi formula in the statement
  have hr_formula :
      r = (Real.Gamma ((m : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
        Real.pi ^ ((d : ℝ) / 2) * l ^ (-(n : ℤ)) * (volume B).toReal) ^ (1 / (m : ℝ)) := by
    dsimp only [r]
    congr 1
    unfold unitBallVol
    have hpi : Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2) = Real.pi ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_add Real.pi_pos]
      congr 1
      have hnm : ((n : ℝ) + (m : ℝ)) = (d : ℝ) := by exact_mod_cast (show n + m = d by omega)
      linarith
    have hgn : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hgm : Real.Gamma ((m : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpi_n : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hpi_m : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hl_n : l ^ n ≠ 0 := (pow_pos hl n).ne'
    rw [zpow_neg, zpow_natCast, ← hpi]
    field_simp
  calc ENNReal.ofReal (((m : ℝ) / ((m : ℝ) + 1)) *
          (Real.Gamma ((m : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
            Real.pi ^ ((d : ℝ) / 2) * l ^ (-(n : ℤ)) * (volume B).toReal) ^ (1 / (m : ℝ)) *
          (volume B).toReal)
      = ENNReal.ofReal (((m : ℝ) / ((m : ℝ) + 1)) * r * (volume B).toReal) := by
          rw [hr_formula]
    _ = ∫⁻ q in Rstar, ‖q.2‖ₑ ∂(volume.prod volume) := hRstar_eval.symm
    _ ≤ ∫⁻ q in B', ‖q.2‖ₑ ∂(volume.prod volume) := hcomp
    _ = ∫⁻ x in B, Metric.infEDist x S' := hchange
    _ ≤ ∫⁻ x in B, Metric.infEDist x (S : Set _) :=
        lintegral_mono fun x ↦ hinf_anti x

/-- **Lemma A.3 (`cylinderlemma`)**: For a measurable set `B ⊆ closedBall x₀ l ⊆ ℝ^d` (`l > 0`)
with positive measure and an affine subspace `S ⊆ ℝ^d` of dimension at most `n < d`,
`W(U_B, S) ≥ ((d - n)/(d - n + 1)) *`
`(Γ((d - n)/2 + 1) Γ(n/2 + 1) / π^(d/2) * l^(-n) * m(B))^(1/(d - n))`. -/
theorem cylinderlemma {d n : ℕ} (hnd : n < d)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_meas : MeasurableSet B)
    (hB0 : volume B ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} {l : ℝ} (hl : 0 < l)
    (hB_sub : B ⊆ Metric.closedBall x₀ l)
    (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hS_ne : (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hS_dim : Module.finrank ℝ S.direction ≤ n) :
    ENNReal.ofReal
      (((d - n : ℕ) : ℝ) / (((d - n : ℕ) : ℝ) + 1) *
        (Real.Gamma (((d - n : ℕ) : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
          Real.pi ^ ((d : ℝ) / 2) * l ^ (-(n : ℤ)) * (volume B).toReal) ^
            (1 / ((d - n : ℕ) : ℝ))) ≤
      wassersteinSet (uniformSet B) (S : Set (EuclideanSpace ℝ (Fin d))) := by
  have hB_fin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top
      (by rw [volume_closedBall_fin (by omega) x₀ hl.le]; exact ENNReal.ofReal_ne_top)
      (measure_mono hB_sub)
  have hvol_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB0 hB_fin
  have hS_closed : IsClosed (S : Set (EuclideanSpace ℝ (Fin d))) :=
    S.isClosed_of_finiteDimensional
  have hlow := lintegral_infEDist_le_wassersteinSet (uniformSet B) hS_closed.measurableSet
  refine le_trans ?_ hlow
  rw [uniformSet_def, lintegral_smul_measure, smul_eq_mul]
  have hcyl := cylinderlemma_lintegral hnd hB_meas hl hB_sub S hS_ne hS_dim
  calc ENNReal.ofReal (((d - n : ℕ) : ℝ) / (((d - n : ℕ) : ℝ) + 1) *
          (Real.Gamma (((d - n : ℕ) : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
            Real.pi ^ ((d : ℝ) / 2) * l ^ (-(n : ℤ)) * (volume B).toReal) ^
              (1 / ((d - n : ℕ) : ℝ)))
      = (volume B)⁻¹ *
        ENNReal.ofReal (((d - n : ℕ) : ℝ) / (((d - n : ℕ) : ℝ) + 1) *
          (Real.Gamma (((d - n : ℕ) : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
            Real.pi ^ ((d : ℝ) / 2) * l ^ (-(n : ℤ)) * (volume B).toReal) ^
              (1 / ((d - n : ℕ) : ℝ)) * (volume B).toReal) := by
        conv_rhs =>
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB_fin,
            mul_comm (volume B)⁻¹, mul_assoc, ENNReal.mul_inv_cancel hB0 hB_fin, mul_one]
    _ ≤ (volume B)⁻¹ * ∫⁻ x in B, Metric.infEDist x (S : Set _) := by
        gcongr

/-! ### 3. Theorem 2.3 (`distributiondimensionalitygap`) and Theorem 2.4 (`nlderrorlowerbound`) -/

/-- The dimension-dependent constant `k_{n,d}` appearing in Theorem 2.3. -/
def dimGapConst (n d : ℕ) : ℝ :=
  ((d - n : ℕ) : ℝ) / (((d - n : ℕ) : ℝ) + 1) *
    (Real.Gamma (((d - n : ℕ) : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
      Real.pi ^ ((d : ℝ) / 2)) ^ (1 / ((d - n : ℕ) : ℝ))

lemma dimGapConst_pos {n d : ℕ} (hnd : n < d) : 0 < dimGapConst n d := by
  unfold dimGapConst
  have hm : (0 : ℝ) < ((d - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine mul_pos (div_pos hm (by linarith)) (Real.rpow_pos_of_pos ?_ _)
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))
    (Real.rpow_pos_of_pos Real.pi_pos _)

/-- **Theorem 2.3 (`distributiondimensionalitygap`)**: Let `B ⊆ closedBall x₀ l ⊆ ℝ^d` (`l > 0`)
be measurable with positive Lebesgue measure, let `f : ℝ^n → ℝ^d` (`n < d`) be measurable and
piecewise affine with `N_A ≥ 1` pieces, and let `P` be any probability distribution on `ℝ^n`. Then
`W(U_B, f # P) ≥ dimGapConst n d * (l^(-n) * m(B) / N_A)^(1/(d - n))`. -/
theorem distributiondimensionalitygap {n d N_A : ℕ} (hnd : n < d) (hNA : 1 ≤ N_A)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_meas : MeasurableSet B)
    (hB0 : volume B ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} {l : ℝ} (hl : 0 < l)
    (hB_sub : B ⊆ Metric.closedBall x₀ l)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable f) (hf_pa : IsPiecewiseAffineEuclid f N_A)
    (P : Measure (EuclideanSpace ℝ (Fin n))) :
    ENNReal.ofReal
      (dimGapConst n d * (l ^ (-(n : ℤ)) * (volume B).toReal / (N_A : ℝ)) ^
        (1 / ((d - n : ℕ) : ℝ))) ≤
      wasserstein1 (uniformSet B) (P.map f) := by
  have hB_fin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top
      (by rw [volume_closedBall_fin (by omega) x₀ hl.le]; exact ENNReal.ofReal_ne_top)
      (measure_mono hB_sub)
  have hvol_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB0 hB_fin
  obtain ⟨k, hk_le, pieces, _, hcov, haff⟩ := hf_pa
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    have h0 : (0 : Fin n → ℝ) ∈ (⋃ i : Fin 0, pieces i) := by rw [hcov]; trivial
    simp at h0
  choose A b hAb using haff
  -- For each piece `i : Fin k`, let `S i` be the affine range of `x ↦ A i *ᵥ x + b i` in `ℝ^d`
  let L_lin : Fin k → (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := fun i ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap.comp
      ((Matrix.toLin' (A i)).comp (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap)
  let b_euc : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm (b i)
  let S : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := fun i ↦
    AffineSubspace.mk' (b_euc i) (LinearMap.range (L_lin i))
  have hS_ne : ∀ i, (S i : Set (EuclideanSpace ℝ (Fin d))).Nonempty := fun i ↦
    ⟨b_euc i, AffineSubspace.self_mem_mk' _ _⟩
  have hS_dim : ∀ i, Module.finrank ℝ (S i).direction ≤ n := fun i ↦ by
    rw [AffineSubspace.direction_mk']
    calc Module.finrank ℝ (LinearMap.range (L_lin i))
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.finrank_range_le _
      _ = n := finrank_euclideanSpace_fin
  -- The range of `f` is contained in `S_union := ⋃ i, (S i : Set _)`
  let S_union : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i : Fin k, (S i : Set _)
  have hS_union_closed : IsClosed S_union :=
    isClosed_iUnion_of_finite fun i ↦ (S i).isClosed_of_finiteDimensional
  have hf_mem_S : ∀ x : EuclideanSpace ℝ (Fin n), f x ∈ S_union := by
    intro x
    have hx_cov : (EuclideanSpace.equiv (Fin n) ℝ x) ∈ (⋃ i, pieces i) := by rw [hcov]; trivial
    rw [Set.mem_iUnion] at hx_cov ⊢
    obtain ⟨i, hi⟩ := hx_cov
    refine ⟨i, ?_⟩
    have heq := hAb i (EuclideanSpace.equiv (Fin n) ℝ x) hi
    have hfx : f x = L_lin i x + b_euc i := by
      ext j
      have hj := congrFun heq j
      simpa [L_lin, b_euc, Matrix.toLin'_apply] using hj
    rw [hfx]
    exact AffineSubspace.vadd_mem_mk' _ ⟨x, rfl⟩
  have hsupp : (P.map f) S_unionᶜ = 0 := by
    rw [Measure.map_apply hf_meas hS_union_closed.measurableSet.compl]
    have hempty : f ⁻¹' S_unionᶜ = ∅ := by ext x; simp [hf_mem_S x]
    rw [hempty, measure_empty]
  -- Reduce to `∫⁻ x, infEDist x S_union ∂(uniformSet B)`
  have hbase := lintegral_infEDist_le_wasserstein1 (uniformSet B) (P.map f)
    hS_union_closed.measurableSet hsupp
  refine le_trans ?_ hbase
  rw [uniformSet_def, lintegral_smul_measure, smul_eq_mul]
  -- Partition `B` into disjoint measurable sets `B_i` where `S_i` is the first nearest subspace
  let Bi : Fin k → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
    {x ∈ B | (∀ j : Fin k, Metric.infDist x (S i : Set _) ≤ Metric.infDist x (S j : Set _)) ∧
      (∀ j : Fin k, j < i → Metric.infDist x (S i : Set _) < Metric.infDist x (S j : Set _))}
  have hBi_meas : ∀ i, MeasurableSet (Bi i) := fun i ↦ by
    have heq : Bi i = B ∩
        ((⋂ j : Fin k, {x | Metric.infDist x (S i : Set _) ≤ Metric.infDist x (S j : Set _)}) ∩
         (⋂ j : Fin k, ⋂ _ : j < i,
           {x | Metric.infDist x (S i : Set _) < Metric.infDist x (S j : Set _)})) := by
      ext x
      simp only [Bi, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    refine hB_meas.inter ((MeasurableSet.iInter fun j ↦ ?_).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_))
    · exact measurableSet_le (Metric.continuous_infDist_pt _).measurable
        (Metric.continuous_infDist_pt _).measurable
    · exact measurableSet_lt (Metric.continuous_infDist_pt _).measurable
        (Metric.continuous_infDist_pt _).measurable
  have hBi_disj : Pairwise (Function.onFun Disjoint Bi) := by
    intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hx₁.2.1 i₂, hx₂.2.2 i₁ hlt]
    · linarith [hx₂.2.1 i₁, hx₁.2.2 i₂ hgt]
  have hBi_union : (⋃ i : Fin k, Bi i) = B := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩; exact hi.1
    · intro hxB
      have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
        (fun i : Fin k ↦ Metric.infDist x (S i : Set _)) hne_fin
      let minSet : Finset (Fin k) := Finset.univ.filter fun i ↦
        Metric.infDist x (S i : Set _) = Metric.infDist x (S i₀ : Set _)
      have hmin_ne : minSet.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      let i_star := minSet.min' hmin_ne
      have hi_mem : i_star ∈ minSet := Finset.min'_mem minSet hmin_ne
      have hi_eq : Metric.infDist x (S i_star : Set _) = Metric.infDist x (S i₀ : Set _) :=
        (Finset.mem_filter.mp hi_mem).2
      refine ⟨i_star, hxB, fun j ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hi_eq]; exact hi₀ j (Finset.mem_univ j)
      · have hle : Metric.infDist x (S i_star : Set _) ≤ Metric.infDist x (S j : Set _) := by
          rw [hi_eq]; exact hi₀ j (Finset.mem_univ j)
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hj_mem : j ∈ minSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm.trans hi_eq⟩
        exact not_lt.mpr (Finset.min'_le minSet j hj_mem) hj
  have hBi_inf : ∀ i, ∀ x ∈ Bi i,
      Metric.infEDist x S_union = Metric.infEDist x (S i : Set _) := by
    intro i x hx
    apply le_antisymm
    · have hsub : (S i : Set (EuclideanSpace ℝ (Fin d))) ⊆ S_union :=
        Set.subset_iUnion (fun j : Fin k ↦ (S j : Set (EuclideanSpace ℝ (Fin d)))) i
      exact Metric.infEDist_anti hsub
    · rw [Metric.infEDist_iUnion]
      refine le_iInf fun j ↦ ?_
      rw [← ofReal_infDist_eq_infEDist (hS_ne i), ← ofReal_infDist_eq_infEDist (hS_ne j)]
      exact ENNReal.ofReal_le_ofReal (hx.2.1 j)
  -- Split the integral over `B = ⋃ i, Bi i` and apply `cylinderlemma_lintegral` on each `Bi i`
  have hsplit_int : ∫⁻ x in B, Metric.infEDist x S_union =
      ∑ i : Fin k, ∫⁻ x in Bi i, Metric.infEDist x (S i : Set _) := by
    rw [← hBi_union, lintegral_iUnion hBi_meas hBi_disj, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact setLIntegral_congr_fun (hBi_meas i) (hBi_inf i)
  rw [hsplit_int]
  set m : ℕ := d - n
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set c_const : ℝ := dimGapConst n d * (l ^ (-(n : ℤ))) ^ (1 / (m : ℝ))
  have hc_pos : 0 < c_const :=
    mul_pos (dimGapConst_pos hnd) (Real.rpow_pos_of_pos (zpow_pos hl _) _)
  have hterm_ge : ∀ i : Fin k,
      ENNReal.ofReal (c_const * (volume (Bi i)).toReal ^ (1 + 1 / (m : ℝ))) ≤
        ∫⁻ x in Bi i, Metric.infEDist x (S i : Set _) := by
    intro i
    have hcyl := cylinderlemma_lintegral hnd (hBi_meas i) hl (fun x hx ↦ hB_sub hx.1)
      (S i) (hS_ne i) (hS_dim i)
    refine le_trans ?_ hcyl
    refine ENNReal.ofReal_le_ofReal ?_
    have hbi_nn : 0 ≤ (volume (Bi i)).toReal := ENNReal.toReal_nonneg
    have h1 : (Real.Gamma ((m : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
        Real.pi ^ ((d : ℝ) / 2) * l ^ (-(n : ℤ)) * (volume (Bi i)).toReal) ^ (1 / (m : ℝ)) =
      (Real.Gamma ((m : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
        Real.pi ^ ((d : ℝ) / 2)) ^ (1 / (m : ℝ)) *
      (l ^ (-(n : ℤ))) ^ (1 / (m : ℝ)) *
      (volume (Bi i)).toReal ^ (1 / (m : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hbi_nn,
        Real.mul_rpow (by positivity) (zpow_pos hl _).le]
    have hpow_add : (volume (Bi i)).toReal ^ (1 + 1 / (m : ℝ)) =
        (volume (Bi i)).toReal ^ (1 / (m : ℝ)) * (volume (Bi i)).toReal := by
      rcases hbi_nn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity), mul_zero]
      · rw [Real.rpow_add hpos, Real.rpow_one, mul_comm]
    rw [h1, hpow_add]
    dsimp only [c_const, dimGapConst]
    linarith
  -- Sum volumes: `∑ i, (volume (Bi i)).toReal = (volume B).toReal`
  have hsum_vol : ∑ i : Fin k, (volume (Bi i)).toReal = (volume B).toReal := by
    have hmeas_sum : ∑ i : Fin k, volume (Bi i) = volume B := by
      rw [← hBi_union, measure_iUnion hBi_disj hBi_meas, tsum_fintype]
    rw [← ENNReal.toReal_sum fun i _ ↦
        ne_top_of_le_ne_top hB_fin (measure_mono (show Bi i ⊆ B from fun _ hx ↦ hx.1)),
      hmeas_sum]
  -- Jensen's inequality for `t ↦ t ^ (1 + 1/m)` on `[0, ∞)`
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (1 + 1 / (m : ℝ))) :=
    convexOn_rpow (by linarith [div_pos zero_lt_one hm_pos])
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hjensen :
      ((volume B).toReal / (k : ℝ)) ^ (1 + 1 / (m : ℝ)) ≤
        (k : ℝ)⁻¹ * ∑ i : Fin k, (volume (Bi i)).toReal ^ (1 + 1 / (m : ℝ)) := by
    have h := hconv.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin k ↦ (k : ℝ)⁻¹)
      (p := fun i : Fin k ↦ (volume (Bi i)).toReal)
      (fun _ _ ↦ inv_nonneg.mpr hk_rpos.le)
      (by simp [mul_inv_cancel₀ hk_rpos.ne'])
      (fun _ _ ↦ ENNReal.toReal_nonneg)
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum_vol] at h
    rwa [inv_mul_eq_div] at h
  have hsum_rpow :
      (k : ℝ) * ((volume B).toReal / (k : ℝ)) ^ (1 + 1 / (m : ℝ)) ≤
        ∑ i : Fin k, (volume (Bi i)).toReal ^ (1 + 1 / (m : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hjensen hk_rpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hk_rpos.ne', one_mul] at this
  -- Combine with `k ≤ N_A`
  have hk_le_NA : (k : ℝ) ≤ (N_A : ℝ) := Nat.cast_le.mpr hk_le
  have hNA_pos : (0 : ℝ) < (N_A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfinal_real :
      dimGapConst n d * (l ^ (-(n : ℤ)) * (volume B).toReal / (N_A : ℝ)) ^ (1 / (m : ℝ)) *
          (volume B).toReal ≤
        c_const * ∑ i : Fin k, (volume (Bi i)).toReal ^ (1 + 1 / (m : ℝ)) := by
    have h1 : (l ^ (-(n : ℤ)) * (volume B).toReal / (N_A : ℝ)) ^ (1 / (m : ℝ)) =
        (l ^ (-(n : ℤ))) ^ (1 / (m : ℝ)) * ((volume B).toReal / (N_A : ℝ)) ^ (1 / (m : ℝ)) := by
      rw [mul_div_assoc, Real.mul_rpow (zpow_pos hl _).le (div_nonneg hvol_pos.le hNA_pos.le)]
    have h2 : ((volume B).toReal / (N_A : ℝ)) ^ (1 / (m : ℝ)) ≤
        ((volume B).toReal / (k : ℝ)) ^ (1 / (m : ℝ)) :=
      Real.rpow_le_rpow (div_nonneg hvol_pos.le hNA_pos.le)
        (div_le_div_of_nonneg_left hvol_pos.le hk_rpos hk_le_NA) (by positivity)
    have h3 : ((volume B).toReal / (k : ℝ)) ^ (1 / (m : ℝ)) * (volume B).toReal =
        (k : ℝ) * ((volume B).toReal / (k : ℝ)) ^ (1 + 1 / (m : ℝ)) := by
      rw [Real.rpow_add (div_pos hvol_pos hk_rpos), Real.rpow_one]
      field_simp
    calc dimGapConst n d * (l ^ (-(n : ℤ)) * (volume B).toReal / (N_A : ℝ)) ^ (1 / (m : ℝ)) *
            (volume B).toReal
        = c_const * (((volume B).toReal / (N_A : ℝ)) ^ (1 / (m : ℝ)) * (volume B).toReal) := by
            rw [h1]; dsimp [c_const]; ring
      _ ≤ c_const * (((volume B).toReal / (k : ℝ)) ^ (1 / (m : ℝ)) * (volume B).toReal) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hvol_pos.le) hc_pos.le
      _ = c_const * ((k : ℝ) * ((volume B).toReal / (k : ℝ)) ^ (1 + 1 / (m : ℝ))) := by rw [h3]
      _ ≤ c_const * ∑ i : Fin k, (volume (Bi i)).toReal ^ (1 + 1 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_rpow hc_pos.le
  calc ENNReal.ofReal (dimGapConst n d *
          (l ^ (-(n : ℤ)) * (volume B).toReal / (N_A : ℝ)) ^ (1 / (m : ℝ)))
      = (volume B)⁻¹ * ENNReal.ofReal (dimGapConst n d *
          (l ^ (-(n : ℤ)) * (volume B).toReal / (N_A : ℝ)) ^ (1 / (m : ℝ)) *
          (volume B).toReal) := by
          conv_rhs =>
            rw [ENNReal.ofReal_mul (mul_nonneg (dimGapConst_pos hnd).le (by positivity)),
              ENNReal.ofReal_toReal hB_fin, mul_comm (volume B)⁻¹, mul_assoc,
              ENNReal.mul_inv_cancel hB0 hB_fin, mul_one]
    _ ≤ (volume B)⁻¹ * ENNReal.ofReal
          (c_const * ∑ i : Fin k, (volume (Bi i)).toReal ^ (1 + 1 / (m : ℝ))) := by
          gcongr
    _ = (volume B)⁻¹ * ∑ i : Fin k,
          ENNReal.ofReal (c_const * (volume (Bi i)).toReal ^ (1 + 1 / (m : ℝ))) := by
          congr 1
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
    _ ≤ (volume B)⁻¹ * ∑ i : Fin k, ∫⁻ x in Bi i, Metric.infEDist x (S i : Set _) := by
          gcongr
          exact hterm_ge _

/-- The dimension-dependent constant `k'_{n,d}` for the unit hypercube in Theorem 2.4. -/
def unitCubeLowerConst (n d : ℕ) : ℝ :=
  dimGapConst n d * ((Real.sqrt d / 2) ^ (-(n : ℤ))) ^ (1 / ((d - n : ℕ) : ℝ))

lemma unitCubeLowerConst_pos {n d : ℕ} (hnd : n < d) : 0 < unitCubeLowerConst n d := by
  unfold unitCubeLowerConst
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (dimGapConst_pos hnd)
    (Real.rpow_pos_of_pos (zpow_pos (div_pos (Real.sqrt_pos.mpr hd_pos) two_pos) _) _)

/-- **Theorem 2.4 (`nlderrorlowerbound`)**: For `1 ≤ n < d` and any ReLU generative network
`Φ : ℝ^n → ℝ^d` with `L = Φ.length ≥ 1` layers and `totalNodes Φ ≤ N`,
`W(Φ # U([0, 1]^n), U([0, 1]^d)) ≥`
`unitCubeLowerConst n d * (e * N / (n * L) + e)^(-(n * L) / (d - n))`. -/
theorem nlderrorlowerbound {n d N : ℕ} (hn : 1 ≤ n) (hnd : n < d)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = d)
    (hN : totalNodes Φ ≤ N) :
    let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm
        (Φ.realizeAt NeuralNetwork.relu hin hout (EuclideanSpace.equiv (Fin n) ℝ x))
    ENNReal.ofReal
      (unitCubeLowerConst n d *
        (Real.exp 1 * ((N : ℝ) / (n * Φ.length)) + Real.exp 1) ^
          (-((n * Φ.length : ℕ) : ℝ) / ((d - n : ℕ) : ℝ))) ≤
      wasserstein1 ((uniformCube n).map f) (uniformCube d) := by
  intro f
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < Real.sqrt d / 2 := div_pos (Real.sqrt_pos.mpr hd_pos) two_pos
  -- `unitCube d` is contained in the closed ball centered at `(1/2, ..., 1/2)` of radius `√d / 2`
  let center : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ ↦ (1 / 2 : ℝ))
  have hcube_sub : unitCube d ⊆ Metric.closedBall center (Real.sqrt d / 2) := by
    intro x hx
    rw [mem_unitCube] at hx
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin d, ‖(x - center) i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun i ↦ by
      have ⟨h0, h1⟩ := hx i
      have hi : (x - center) i = x i - 1 / 2 := by simp [center]
      rw [hi, Real.norm_eq_abs, sq_abs]
      have habs : |x i - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (x i - 1 / 2)]
    have hsum : ∑ i : Fin d, ‖(x - center) i‖ ^ 2 ≤ (d : ℝ) * (1 / 2 : ℝ) ^ 2 := by
      calc ∑ i : Fin d, ‖(x - center) i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (d : ℝ) * (1 / 2 : ℝ) ^ 2 := by simp
    calc √(∑ i : Fin d, ‖(x - center) i‖ ^ 2)
        ≤ √((d : ℝ) * (1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * (1 / 2) := by rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt d / 2 := by ring
  -- Apply Lemma 2.1 to get `N_A` pieces with `N_A ≤ (e * N / (n * L) + e)^(n * L)`
  obtain ⟨N_A, hpa, hNA_bd⟩ := multidimAffinePiece Φ (by omega) hN
  have hNA_pos : 1 ≤ N_A := by
    by_contra h0
    have h0' : N_A = 0 := by omega
    obtain ⟨k, hk, pieces, _, hcov, _⟩ := hpa
    have hk0 : k = 0 := by omega
    subst hk0
    have hmem : (0 : Fin Φ.inDim → ℝ) ∈ (⋃ i : Fin 0, pieces i) := by rw [hcov]; trivial
    simp at hmem
  have hf_pa : IsPiecewiseAffineEuclid f N_A := by
    obtain ⟨k, hk, pieces, hconv, hcov, haff⟩ := hpa
    refine ⟨k, hk, fun i ↦ (NeuralNetwork.castVec hin) ⁻¹' pieces i, ?_, ?_, fun i ↦ ?_⟩
    · intro i x hx y hy a b ha hb hab
      change NeuralNetwork.castVec hin (a • x + b • y) ∈ pieces i
      rw [NeuralNetwork.castVec_add, NeuralNetwork.castVec_smul, NeuralNetwork.castVec_smul]
      exact hconv i hx hy ha hb hab
    · ext x
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      have hmem : NeuralNetwork.castVec hin x ∈ (⋃ i, pieces i) := by rw [hcov]; trivial
      simpa [Set.mem_iUnion] using hmem
    · obtain ⟨A, b, hAb⟩ := haff i
      refine ⟨Matrix.of fun r c ↦ A (r.cast hout.symm) (c.cast hin.symm),
        fun r ↦ b (r.cast hout.symm), fun x hx ↦ ?_⟩
      have hval := hAb (NeuralNetwork.castVec hin x) hx
      funext r
      have hr := congrFun hval (r.cast hout.symm)
      simp only [f, NeuralNetwork.ANN.realizeAt, NeuralNetwork.castVec_apply, Pi.add_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply] at hr ⊢
      have hsum_eq : ∑ c : Fin n, A (r.cast hout.symm) (c.cast hin.symm) * x c =
          ∑ c : Fin Φ.inDim, A (r.cast hout.symm) c * x (c.cast hin) := by
        refine Fintype.sum_equiv (finCongr hin.symm) _ _ fun c ↦ ?_
        simp
      rw [hsum_eq]
      exact hr
  have hf_meas : Measurable f := by
    have hcont : Continuous f :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
        ((Φ.continuous_realizeAt NeuralNetwork.continuous_relu hin hout).comp
          (EuclideanSpace.equiv (Fin n) ℝ).continuous)
    exact hcont.measurable
  -- Apply Theorem 2.3 to `unitCube d`
  have hgap := distributiondimensionalitygap hnd hNA_pos (measurableSet_unitCube d)
    (by rw [volume_unitCube]; exact one_ne_zero) hl_pos hcube_sub hf_meas hf_pa (uniformCube n)
  have hunif_eq : uniformSet (unitCube d) = uniformCube d := by
    simp [uniformSet_def, uniformCube_def, volume_unitCube]
  rw [hunif_eq] at hgap
  rw [wasserstein1, TauCeti.wassersteinEDist_comm measurable_edist]
  refine le_trans ?_ hgap
  refine ENNReal.ofReal_le_ofReal ?_
  rw [volume_unitCube, ENNReal.toReal_one, mul_one]
  set B_exp : ℝ := Real.exp 1 * ((N : ℝ) / (n * Φ.length)) + Real.exp 1
  have hB_pos : 0 < B_exp := by dsimp [B_exp]; positivity
  have hNA_bd' : (N_A : ℝ) ≤ B_exp ^ (n * Φ.length) := by
    simpa [hin, B_exp] using hNA_bd
  have hinv_le : (B_exp ^ (n * Φ.length))⁻¹ ≤ ((N_A : ℝ))⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (by omega)) hNA_bd'
  set m : ℕ := d - n
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLHS : unitCubeLowerConst n d * B_exp ^ (-((n * Φ.length : ℕ) : ℝ) / (m : ℝ)) =
      dimGapConst n d * ((Real.sqrt d / 2) ^ (-(n : ℤ)) * (B_exp ^ (n * Φ.length))⁻¹) ^
        (1 / (m : ℝ)) := by
    unfold unitCubeLowerConst
    rw [Real.mul_rpow (zpow_pos hl_pos _).le (inv_nonneg.mpr (pow_nonneg hB_pos.le _)), mul_assoc]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_neg hB_pos.le, ← Real.rpow_mul hB_pos.le]
    congr 1; ring
  rw [hLHS, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (dimGapConst_pos hnd).le
  exact Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left hinv_le (zpow_pos hl_pos _).le) (by positivity)

end Papers.arxiv_1810_11158
