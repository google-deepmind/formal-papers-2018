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

public import Papers.arxiv_1806_04636.AhlforsRegularity

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Covering.PackingNumber

/-!
# Convolution Decay Estimate (O'Neil Lemma 5.8)

Formalization of Lemma 4.2 (2) (O'Neil Lemma 5.8) from Bilel Selmi,
*Multifractal dimensions for projections of measures* (`arXiv:1806.04636v1`,
`main.tex`, lines 1120–1133), proved under standard Lean axioms.

## Source correspondence

- Lemma 4.2 (2) (`main.tex:1120-1133`): `ae_radialConv_le_rpow_mul_measure_closedBall`
  (for all `0 ≤ s ≤ m`).

## Formalization notes

None.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1806_04636

section ConvolutionDecay

private lemma dist_le_of_edist_nnreal {α : Type*} [PseudoMetricSpace α] {x y : α} {r : ℝ≥0}
    (h : edist x y ≤ r) : dist x y ≤ r := by
  rwa [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist] at h

private lemma card_le_ofReal_of_mul_le {α : Type*} (W : Finset α) {a b c : ℝ} (ha : 0 < a)
    (h : (W.card : ℝ≥0∞) * ENNReal.ofReal a ≤ ENNReal.ofReal b) (hbc : a⁻¹ * b = c) :
    (W.card : ℝ≥0∞) ≤ ENNReal.ofReal c := by
  rw [← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr ha).ne')
    (.inl ENNReal.ofReal_ne_top), ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos ha,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), hbc] at h
  exact h

private lemma lintegral_Ioc_inv_le_natCast (k : ℕ) :
    ∫⁻ u in Ioc ((2 : ℝ) ^ (-(k + 2 : ℝ))) (1 / 4), ENNReal.ofReal u⁻¹ ≤ k := by
  induction k with
  | zero =>
    rw [show (2 : ℝ) ^ (-((0 : ℕ) + 2 : ℝ)) = 1 / 4 by norm_num, Ioc_self,
      Measure.restrict_empty, lintegral_zero_measure]; simp
  | succ k ih =>
    let a : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) + 2 : ℝ))
    let b : ℝ := (2 : ℝ) ^ (-(k + 2 : ℝ))
    have ha0 : 0 < a := Real.rpow_pos_of_pos zero_lt_two _
    have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le one_le_two (by simp; linarith)
    have hb4 : b ≤ 1 / 4 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (show -(k + 2 : ℝ) ≤ -2 by linarith)).trans_eq
        (by norm_num)
    have hba : b = 2 * a := by
      dsimp [a, b]; push_cast
      rw [show -(↑k + 2 : ℝ) = -((↑k + 1) + 2) + 1 by ring, Real.rpow_add zero_lt_two,
        Real.rpow_one, mul_comm]
    have hpiece : ∫⁻ u in Ioc a b, ENNReal.ofReal u⁻¹ ≤ 1 := by
      calc ∫⁻ u in Ioc a b, ENNReal.ofReal u⁻¹
          ≤ ∫⁻ _ in Ioc a b, ENNReal.ofReal a⁻¹ := setLIntegral_mono' measurableSet_Ioc
            fun u hu ↦ ENNReal.ofReal_le_ofReal (inv_anti₀ ha0 hu.1.le)
        _ = ENNReal.ofReal a⁻¹ * ENNReal.ofReal (b - a) := by
            rw [setLIntegral_const, Real.volume_Ioc]
        _ = 1 := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha0.le), hba, show 2 * a - a = a by ring,
              inv_mul_cancel₀ ha0.ne', ENNReal.ofReal_one]
    calc ∫⁻ u in Ioc a (1 / 4), ENNReal.ofReal u⁻¹
        ≤ (∫⁻ u in Ioc a b, ENNReal.ofReal u⁻¹) + (∫⁻ u in Ioc b (1 / 4), ENNReal.ofReal u⁻¹) := by
          rw [← Ioc_union_Ioc_eq_Ioc hab hb4]; exact lintegral_union_le _ _ _
      _ ≤ 1 + (k : ℝ≥0∞) := add_le_add hpiece ih
      _ = ↑(k + 1) := by push_cast; ring

private lemma lintegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ a in ⋃ b ∈ s, t b, f a ∂μ ≤ ∑ b ∈ s, ∫⁻ a in t b, f a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact (lintegral_union_le f (t a) (⋃ b ∈ s, t b)).trans (add_le_add le_rfl ih)

private lemma exists_cthickening_bound {n : ℕ} {K E : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKE : K ⊆ E) {η : Measure (EuclideanSpace ℝ (Fin n))} {s C : ℝ}
    (hη : ∀ x ∈ E, ∀ r ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (C⁻¹ * r ^ s) ≤ η (closedBall x r) ∧
      η (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ∃ Mη > 0, ∀ δ ≤ (1 / 4 : ℝ), η (cthickening δ K) ≤ ENNReal.ofReal Mη := by
  obtain ⟨F, hFK, hF_fin, hF_cov⟩ :=
    exists_finite_isCover_of_isCompact (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) hK
  refine ⟨max 1 ((hF_fin.toFinset.card : ℝ) * C), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun δ hδ ↦ ?_⟩
  have hsub : cthickening δ K ⊆ ⋃ w ∈ hF_fin.toFinset, closedBall w 1 := fun y hy ↦ by
    have hinf : infEDist y K < ENNReal.ofReal (1 / 3) := (mem_cthickening_iff.mp hy).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith))
    obtain ⟨z, hzK, hyz⟩ := infEDist_lt_iff.mp hinf
    obtain ⟨w, hwF, hzw⟩ := hF_cov hzK
    refine mem_iUnion₂.mpr ⟨w, hF_fin.mem_toFinset.mpr hwF, mem_closedBall.mpr ?_⟩
    have h1 : dist y z < 1 / 3 := by rwa [← edist_lt_ofReal]
    have h2 : dist z w ≤ 1 / 2 := (dist_le_of_edist_nnreal hzw).trans_eq (by norm_num)
    exact (dist_triangle y z w).trans_lt (by linarith) |>.le
  calc η (cthickening δ K)
      ≤ η (⋃ w ∈ hF_fin.toFinset, closedBall w 1) := measure_mono hsub
    _ ≤ ∑ w ∈ hF_fin.toFinset, η (closedBall w 1) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _w ∈ hF_fin.toFinset, ENNReal.ofReal C := Finset.sum_le_sum fun w hw ↦
        (hη w (hKE (hFK (hF_fin.mem_toFinset.mp hw))) 1 ⟨zero_lt_one, le_rfl⟩).2.trans_eq (by simp)
    _ = ENNReal.ofReal ((hF_fin.toFinset.card : ℝ) * C) := by
        simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (max 1 ((hF_fin.toFinset.card : ℝ) * C)) :=
        ENNReal.ofReal_le_ofReal (le_max_right _ _)

private lemma lintegral_closedBall_cover_le {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ] {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {ρ : ℝ} (hρ : 0 < ρ) {W : Finset (EuclideanSpace ℝ (Fin n))}
    (hWS : ↑W ⊆ Measure.support μ) (hW_cov : IsCover ⟨ρ / 2, (half_pos hρ).le⟩ S ↑W)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {M : ℝ≥0∞} (hf : ∀ x ∈ S, f x ≤ M) :
    ∫⁻ x in S, f x / μ (closedBall x ρ) ∂μ ≤ (W.card : ℝ≥0∞) * M := by
  have hpt : ∀ x, S.indicator (fun x ↦ f x / μ (closedBall x ρ)) x ≤
      ∑ w ∈ W, (closedBall w (ρ / 2)).indicator (fun _ ↦ M / μ (closedBall w (ρ / 2))) x :=
    fun x ↦ by
      by_cases hx : x ∈ S
      · obtain ⟨w, hwW, hxw⟩ := hW_cov hx
        have hdist : dist x w ≤ ρ / 2 := dist_le_of_edist_nnreal hxw
        have hsub : closedBall w (ρ / 2) ⊆ closedBall x ρ := fun y hy ↦ mem_closedBall.mpr
          ((dist_triangle y w x).trans (by linarith [mem_closedBall.mp hy, dist_comm x w]))
        rw [indicator_of_mem hx]
        refine (ENNReal.div_le_div (hf x hx) (measure_mono hsub)).trans ?_
        simpa [mem_closedBall.mpr hdist] using Finset.single_le_sum
          (f := fun w ↦ (closedBall w (ρ / 2)).indicator (fun _ ↦ M / μ (closedBall w (ρ / 2))) x)
          (fun _ _ ↦ by positivity) (Finset.mem_coe.mp hwW)
      · simp [hx]
  calc ∫⁻ x in S, f x / μ (closedBall x ρ) ∂μ
      = ∫⁻ x, S.indicator (fun x ↦ f x / μ (closedBall x ρ)) x ∂μ :=
        (lintegral_indicator hS _).symm
    _ ≤ ∫⁻ x, ∑ w ∈ W, (closedBall w (ρ / 2)).indicator
          (fun _ ↦ M / μ (closedBall w (ρ / 2))) x ∂μ := lintegral_mono hpt
    _ = ∑ w ∈ W, ∫⁻ x, (closedBall w (ρ / 2)).indicator
          (fun _ ↦ M / μ (closedBall w (ρ / 2))) x ∂μ :=
        lintegral_finsetSum _ fun _ _ ↦ measurable_const.indicator measurableSet_closedBall
    _ ≤ ∑ _w ∈ W, M := Finset.sum_le_sum fun w hw ↦ by
        rw [lintegral_indicator measurableSet_closedBall, lintegral_const,
          Measure.restrict_apply MeasurableSet.univ, univ_inter]
        have hpos : μ (closedBall w (ρ / 2)) ≠ 0 := ((Measure.mem_support_iff_forall w).mp
          (hWS hw) _ (closedBall_mem_nhds w (half_pos hρ))).ne'
        exact (ENNReal.div_mul_cancel hpos (measure_ne_top μ _)).le
    _ = (W.card : ℝ≥0∞) * M := by simp [nsmul_eq_mul]

private lemma lintegral_inv_measure_closedBall_le {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hK : IsCompact (Measure.support μ)) {E : Set (EuclideanSpace ℝ (Fin n))}
    (hKE : Measure.support μ ⊆ E) {η : Measure (EuclideanSpace ℝ (Fin n))}
    {s C Mη : ℝ} (hC0 : 0 < C)
    (hη : ∀ x ∈ E, ∀ r ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (C⁻¹ * r ^ s) ≤ η (closedBall x r) ∧
      η (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s))
    (hcthick : ∀ δ ≤ (1 / 4 : ℝ), η (cthickening δ (Measure.support μ)) ≤ ENNReal.ofReal Mη)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    ∫⁻ x in Measure.support μ, (μ (closedBall x ρ))⁻¹ ∂μ ≤
      ENNReal.ofReal (Mη * C * 4 ^ s * ρ ^ (-s)) := by
  let K := Measure.support μ
  let ρNN : ℝ≥0 := ⟨ρ / 2, (half_pos hρ).le⟩
  have hρNN : (ρNN : ℝ) / 2 = ρ / 4 := by change (ρ / 2) / 2 = ρ / 4; ring
  have hpos_m : 0 < C⁻¹ * (ρ / 4) ^ s :=
    mul_pos (inv_pos.mpr hC0) (Real.rpow_pos_of_pos (by positivity) s)
  have hm_low : ∀ w ∈ K, ENNReal.ofReal (C⁻¹ * (ρ / 4) ^ s) ≤
      η (closedBall w ((ρNN : ℝ) / 2)) := fun w hw ↦ by
    rw [hρNN]; exact (hη w (hKE hw) (ρ / 4) ⟨by positivity, by linarith⟩).1
  have hth_top : η (cthickening ((ρNN : ℝ) / 2) K) ≠ ⊤ := by
    rw [hρNN]; exact ((hcthick (ρ / 4) (by linarith)).trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨W, hWK, hW_cov, _, hW_card⟩ := TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall
    hm_low (ENNReal.ofReal_pos.mpr hpos_m).ne' hth_top
  have hW_le : (W.card : ℝ≥0∞) ≤ ENNReal.ofReal (Mη * C * 4 ^ s * ρ ^ (-s)) := by
    refine card_le_ofReal_of_mul_le W hpos_m
      (hW_card.trans (by rw [hρNN]; exact hcthick (ρ / 4) (by linarith))) ?_
    rw [Real.div_rpow hρ.le (by norm_num), Real.rpow_neg hρ.le]; field_simp [hC0.ne']
  have hcov := lintegral_closedBall_cover_le μ hK.isClosed.measurableSet hρ hWK hW_cov
    (f := fun _ ↦ 1) (M := 1) fun _ _ ↦ le_rfl
  simp only [one_div, mul_one] at hcov
  exact hcov.trans hW_le

private lemma lintegral_div_measure_closedBall_le {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hK : IsCompact (Measure.support μ)) {E : Set (EuclideanSpace ℝ (Fin n))}
    (hKE : Measure.support μ ⊆ E) {η : Measure (EuclideanSpace ℝ (Fin n))}
    {s C Mη : ℝ} (hC0 : 0 < C)
    (hη : ∀ x ∈ E, ∀ r ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (C⁻¹ * r ^ s) ≤ η (closedBall x r) ∧
      η (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s))
    (hcthick : ∀ δ ≤ (1 / 4 : ℝ), η (cthickening δ (Measure.support μ)) ≤ ENNReal.ofReal Mη)
    {ρ u : ℝ} (hρ : 0 < ρ) (hρu : ρ ≤ u) (hu4 : u ≤ 1 / 4) :
    ∫⁻ x in Measure.support μ, μ (closedBall x u) / μ (closedBall x ρ) ∂μ ≤
      ENNReal.ofReal (C ^ 4 * 48 ^ s * (u / ρ) ^ s) := by
  classical
  let K := Measure.support μ
  have hμ_supp : μ.restrict K = μ :=
    Measure.restrict_eq_self_of_ae_mem (eventually_mem_set.mpr Measure.support_mem_ae)
  have hu0 : 0 < u := hρ.trans_le hρu
  let uNN : ℝ≥0 := ⟨u / 2, (half_pos hu0).le⟩
  let ρNN : ℝ≥0 := ⟨ρ / 2, (half_pos hρ).le⟩
  have huNN : (uNN : ℝ) / 2 = u / 4 := by change (u / 2) / 2 = u / 4; ring
  have hρNN : (ρNN : ℝ) / 2 = ρ / 4 := by change (ρ / 2) / 2 = ρ / 4; ring
  have hpos_z : 0 < C⁻¹ * (u / 4) ^ s :=
    mul_pos (inv_pos.mpr hC0) (Real.rpow_pos_of_pos (by positivity) s)
  have hz_low : ∀ z ∈ K, ENNReal.ofReal (C⁻¹ * (u / 4) ^ s) ≤
      η (closedBall z ((uNN : ℝ) / 2)) := fun z hz ↦ by
    rw [huNN]; exact (hη z (hKE hz) (u / 4) ⟨by positivity, by linarith⟩).1
  have hthz_top : η (cthickening ((uNN : ℝ) / 2) K) ≠ ⊤ := by
    rw [huNN]; exact ((hcthick (u / 4) (by linarith)).trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨Z, hZK, hZ_cov, hZ_disj, _⟩ := TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall
    hz_low (ENNReal.ofReal_pos.mpr hpos_z).ne' hthz_top
  have hZ_sum : ∑ z ∈ Z, μ (closedBall z (2 * u)) ≤ ENNReal.ofReal (C ^ 2 * 12 ^ s) := by
    have hmult : ∀ y ∈ K, ∑ z ∈ Z, (closedBall z (2 * u)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ≤
        ENNReal.ofReal (C ^ 2 * 12 ^ s) := fun y hy ↦ by
      let Zy := Z.filter (fun z ↦ y ∈ closedBall z (2 * u))
      rw [show ∑ z ∈ Z, (closedBall z (2 * u)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y =
          (Zy.card : ℝ≥0∞) by simp_rw [indicator_apply, Finset.sum_boole]; rfl]
      have hsub : ⋃ z ∈ Zy, closedBall z (u / 4) ⊆ closedBall y (3 * u) :=
        iUnion₂_subset fun z hz w hw ↦ mem_closedBall.mpr ((dist_triangle w z y).trans (by
          have hzy : dist y z ≤ 2 * u := (Finset.mem_filter.mp hz).2
          rw [mem_closedBall] at hw; rw [dist_comm z y]; linarith))
      have hdisj : (Zy : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
          fun z ↦ closedBall z (u / 4) := by
        simpa only [huNN] using hZ_disj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ Z))
      have hlow : (Zy.card : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * (u / 4) ^ s) ≤
          η (closedBall y (3 * u)) :=
        calc (Zy.card : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * (u / 4) ^ s)
            = ∑ _z ∈ Zy, ENNReal.ofReal (C⁻¹ * (u / 4) ^ s) := by simp [nsmul_eq_mul]
          _ ≤ ∑ z ∈ Zy, η (closedBall z (u / 4)) := Finset.sum_le_sum fun z hz ↦
              (hη z (hKE (hZK (Finset.mem_filter.mp hz).1)) (u / 4) ⟨by positivity, by linarith⟩).1
          _ = η (⋃ z ∈ Zy, closedBall z (u / 4)) :=
              (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_closedBall).symm
          _ ≤ η (closedBall y (3 * u)) := measure_mono hsub
      refine card_le_ofReal_of_mul_le Zy hpos_z
        (hlow.trans (hη y (hKE hy) (3 * u) ⟨by positivity, by linarith⟩).2) ?_
      rw [Real.div_rpow hu0.le (by norm_num), Real.mul_rpow (by norm_num) hu0.le]
      have hu_ne : u ^ s ≠ 0 := (Real.rpow_pos_of_pos hu0 s).ne'
      calc (C⁻¹ * (u ^ s / (4 : ℝ) ^ s))⁻¹ * (C * ((3 : ℝ) ^ s * u ^ s))
          = C ^ 2 * ((3 : ℝ) ^ s * (4 : ℝ) ^ s) := by field_simp [hC0.ne', hu_ne]
        _ = C ^ 2 * 12 ^ s := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    calc ∑ z ∈ Z, μ (closedBall z (2 * u))
        = ∑ z ∈ Z, ∫⁻ y in K, (closedBall z (2 * u)).indicator (fun _ ↦ 1) y ∂μ :=
          Finset.sum_congr rfl fun z _ ↦ by
            rw [setLIntegral_indicator measurableSet_closedBall, setLIntegral_const,
              ← Measure.restrict_apply measurableSet_closedBall, hμ_supp, one_mul]
      _ = ∫⁻ y in K, ∑ z ∈ Z, (closedBall z (2 * u)).indicator (fun _ ↦ 1) y ∂μ :=
          (lintegral_finsetSum _ fun _ _ ↦ measurable_const.indicator measurableSet_closedBall).symm
      _ ≤ ∫⁻ _ in K, ENNReal.ofReal (C ^ 2 * 12 ^ s) ∂μ :=
          setLIntegral_mono' hK.isClosed.measurableSet hmult
      _ ≤ ENNReal.ofReal (C ^ 2 * 12 ^ s) := by
          rw [setLIntegral_const]
          exact mul_le_of_le_one_right (by positivity)
            ((measure_mono (subset_univ K)).trans_eq measure_univ)
  have hSz_bound : ∀ z ∈ Z, ∫⁻ x in K ∩ closedBall z (u / 2),
      μ (closedBall x u) / μ (closedBall x ρ) ∂μ ≤
        ENNReal.ofReal (C ^ 2 * 4 ^ s * (u / ρ) ^ s) * μ (closedBall z (2 * u)) := fun z hzZ ↦ by
    let Sz := K ∩ closedBall z (u / 2)
    have hpos_w : 0 < C⁻¹ * (ρ / 4) ^ s :=
      mul_pos (inv_pos.mpr hC0) (Real.rpow_pos_of_pos (by positivity) s)
    have hw_low : ∀ w ∈ Sz, ENNReal.ofReal (C⁻¹ * (ρ / 4) ^ s) ≤
        η (closedBall w ((ρNN : ℝ) / 2)) := fun w hw ↦ by
      rw [hρNN]; exact (hη w (hKE hw.1) (ρ / 4) ⟨by positivity, by linarith⟩).1
    have hthw_top : η (cthickening ((ρNN : ℝ) / 2) Sz) ≠ ⊤ := by
      rw [hρNN]
      exact ((measure_mono (cthickening_subset_of_subset _ inter_subset_left)).trans
        (hcthick (ρ / 4) (by linarith))).trans_lt ENNReal.ofReal_lt_top |>.ne
    obtain ⟨Wz, hWzS, hWz_cov, _, hWz_card⟩ :=
      TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall hw_low
        (ENNReal.ofReal_pos.mpr hpos_w).ne' hthw_top
    have hth_sub : cthickening ((ρNN : ℝ) / 2) Sz ⊆ closedBall z u := fun y hy ↦ by
      rw [hρNN] at hy
      have hinf : infEDist y Sz < ENNReal.ofReal (u / 2) := (mem_cthickening_iff.mp hy).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (half_pos hu0)).mpr (by linarith))
      obtain ⟨w, hwSz, hyw⟩ := infEDist_lt_iff.mp hinf
      have h1 : dist y w < u / 2 := by rwa [← edist_lt_ofReal]
      exact mem_closedBall.mpr
        ((dist_triangle y w z).trans (by linarith [mem_closedBall.mp hwSz.2]))
    have hWz_le : (Wz.card : ℝ≥0∞) ≤ ENNReal.ofReal (C ^ 2 * 4 ^ s * (u / ρ) ^ s) := by
      refine card_le_ofReal_of_mul_le Wz hpos_w (hWz_card.trans ((measure_mono hth_sub).trans
        (hη z (hKE (hZK hzZ)) u ⟨hu0, by linarith⟩).2)) ?_
      rw [Real.div_rpow hρ.le (by norm_num), Real.div_rpow hu0.le hρ.le]
      have hρs : ρ ^ s ≠ 0 := (Real.rpow_pos_of_pos hρ s).ne'
      field_simp [hC0.ne', hρs]
    have hcov := lintegral_closedBall_cover_le μ
      (hK.isClosed.inter isClosed_closedBall).measurableSet hρ
      (hWzS.trans inter_subset_left) hWz_cov
      (f := fun x ↦ μ (closedBall x u)) (M := μ (closedBall z (2 * u))) fun x hx ↦
        measure_mono fun y hy ↦ mem_closedBall.mpr
          ((dist_triangle y x z).trans (by linarith [mem_closedBall.mp hy, mem_closedBall.mp hx.2]))
    exact hcov.trans (mul_le_mul' hWz_le le_rfl)
  have hK_cov : K ⊆ ⋃ z ∈ Z, K ∩ closedBall z (u / 2) := fun x hx ↦ by
    obtain ⟨z, hzZ, hxz⟩ := hZ_cov hx
    exact mem_iUnion₂.mpr ⟨z, hzZ, hx, mem_closedBall.mpr (dist_le_of_edist_nnreal hxz)⟩
  calc ∫⁻ x in K, μ (closedBall x u) / μ (closedBall x ρ) ∂μ
      ≤ ∫⁻ x in ⋃ z ∈ Z, K ∩ closedBall z (u / 2),
          μ (closedBall x u) / μ (closedBall x ρ) ∂μ := lintegral_mono_set hK_cov
    _ ≤ ∑ z ∈ Z, ∫⁻ x in K ∩ closedBall z (u / 2),
          μ (closedBall x u) / μ (closedBall x ρ) ∂μ := lintegral_biUnion_finset_le _ _ _ _
    _ ≤ ∑ z ∈ Z, ENNReal.ofReal (C ^ 2 * 4 ^ s * (u / ρ) ^ s) * μ (closedBall z (2 * u)) :=
        Finset.sum_le_sum hSz_bound
    _ = ENNReal.ofReal (C ^ 2 * 4 ^ s * (u / ρ) ^ s) * ∑ z ∈ Z, μ (closedBall z (2 * u)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (C ^ 2 * 4 ^ s * (u / ρ) ^ s) * ENNReal.ofReal (C ^ 2 * 12 ^ s) :=
        mul_le_mul' le_rfl hZ_sum
    _ = ENNReal.ofReal (C ^ 4 * 48 ^ s * (u / ρ) ^ s) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [show (48 : ℝ) = 4 * 12 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]; ring

private lemma lintegral_radialConv_div_le {n m : ℕ} (hm : 0 < m)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hK : IsCompact (Measure.support μ)) {E : Set (EuclideanSpace ℝ (Fin n))}
    (hKE : Measure.support μ ⊆ E) {η : Measure (EuclideanSpace ℝ (Fin n))}
    {s C Mη : ℝ} (hsm : s ≤ m) (hC0 : 0 < C) (hMη : 0 < Mη)
    (hη : ∀ x ∈ E, ∀ r ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (C⁻¹ * r ^ s) ≤ η (closedBall x r) ∧
      η (closedBall x r) ≤ ENNReal.ofReal (C * r ^ s))
    (hcthick : ∀ δ ≤ (1 / 4 : ℝ), η (cthickening δ (Measure.support μ)) ≤ ENNReal.ofReal Mη)
    (hmeas_ball : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ μ (closedBall p.1 p.2)))
    (hmeas_ball_r : ∀ r : ℝ, Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ μ (closedBall x r)))
    (k : ℕ) :
    ∫⁻ x in Measure.support μ,
        ENNReal.ofReal (radialConv μ m ((2 : ℝ) ^ (-(k + 2 : ℝ))) x) /
          μ (closedBall x ((2 : ℝ) ^ (-(k + 2 : ℝ)) / 2)) ∂μ ≤
      ENNReal.ofReal (((m : ℝ) * C ^ 4 * 96 ^ s + 4 ^ m * Mη * C * 8 ^ s) * ((k : ℝ) + 1)) := by
  let K := Measure.support μ
  let r_k : ℝ := (2 : ℝ) ^ (-(k + 2 : ℝ))
  let A_main : ℝ := (m : ℝ) * C ^ 4 * 96 ^ s
  let A_tail : ℝ := 4 ^ m * Mη * C * 8 ^ s
  have hrk_pos : 0 < r_k := Real.rpow_pos_of_pos zero_lt_two _
  have hrk_le : r_k ≤ 1 / 4 := (Real.rpow_le_rpow_of_exponent_le one_le_two
    (show -((k : ℝ) + 2) ≤ -2 by linarith)).trans_eq (by norm_num)
  have hm1 : 1 ≤ m := hm
  have hrc_eq : ∀ x, ENNReal.ofReal (radialConv μ m r_k x) = ENNReal.ofReal ((m : ℝ) * r_k ^ m) *
      ∫⁻ u in Ioi r_k, ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) * μ (closedBall x u) := fun x ↦ by
    have hLHS : ENNReal.ofReal (radialConv μ m r_k x) =
        ∫⁻ y, ENNReal.ofReal (radialKernel m r_k (x - y)) ∂μ := by
      rw [radialConv_def]
      exact ofReal_integral_eq_lintegral_ofReal (integrable_radialKernel_sub μ m hrk_pos.le x)
        (Filter.Eventually.of_forall fun y ↦ radialKernel_nonneg m hrk_pos.le (x - y))
    exact hLHS.trans (lintegral_radialKernel_sub_eq μ hm1 hrk_pos x)
  have hsplit_u : ∀ x, ENNReal.ofReal (radialConv μ m r_k x) ≤ ENNReal.ofReal ((m : ℝ) * r_k ^ m) *
      (∫⁻ u in Ioc r_k (1 / 4), ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) * μ (closedBall x u)) +
      ENNReal.ofReal (4 ^ m * r_k ^ m) := fun x ↦ by
    rw [hrc_eq x]
    have hsub_u : Ioi r_k ⊆ Ioc r_k (1 / 4) ∪ Ioi (1 / 4) := fun u hu ↦ by
      by_cases h4 : u ≤ 1 / 4 <;> [left; right] <;> simp_all [Ioi, Ioc]
    have h1 : ∫⁻ u in Ioi r_k, ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) * μ (closedBall x u) ≤
        (∫⁻ u in Ioc r_k (1 / 4), ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) * μ (closedBall x u)) +
        (∫⁻ u in Ioi (1 / 4), ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) * μ (closedBall x u)) :=
      (lintegral_mono_set hsub_u).trans (lintegral_union_le _ _ _)
    have htail : ENNReal.ofReal ((m : ℝ) * r_k ^ m) *
          ∫⁻ u in Ioi (1 / 4), ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) * μ (closedBall x u) ≤
        ENNReal.ofReal (4 ^ m * r_k ^ m) := by
      calc ENNReal.ofReal ((m : ℝ) * r_k ^ m) *
            ∫⁻ u in Ioi (1 / 4), ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) * μ (closedBall x u)
          ≤ ENNReal.ofReal ((m : ℝ) * r_k ^ m) *
              ∫⁻ u in Ioi (1 / 4), ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) :=
            mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun u _ ↦
              mul_le_of_le_one_right (by positivity)
                ((measure_mono (subset_univ _)).trans_eq measure_univ))
        _ = ENNReal.ofReal (r_k ^ m) *
              ∫⁻ u in Ioi (1 / 4), ENNReal.ofReal ((m : ℝ) * u ^ (-((m : ℝ) + 1))) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), mul_assoc,
              mul_left_comm (ENNReal.ofReal (m : ℝ)),
              ← lintegral_const_mul _
                (show Measurable (fun u : ℝ ↦ ENNReal.ofReal (u ^ (-((m : ℝ) + 1)))) from
                  (measurable_id.pow_const _).ennreal_ofReal)]
            congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦
              (ENNReal.ofReal_mul (Nat.cast_nonneg m)).symm
        _ = ENNReal.ofReal (r_k ^ m) * ENNReal.ofReal ((1 / 4 : ℝ) ^ (-(m : ℝ))) := by
            rw [lintegral_rpow_neg_succ_Ioi hm1 (by norm_num)]
        _ = ENNReal.ofReal (4 ^ m * r_k ^ m) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hrk_pos.le m), one_div,
              Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
              Real.rpow_natCast, mul_comm]
    exact (mul_le_mul' le_rfl h1).trans (by rw [mul_add]; exact add_le_add le_rfl htail)
  have hpt_div : ∀ x, ENNReal.ofReal (radialConv μ m r_k x) / μ (closedBall x (r_k / 2)) ≤
      (ENNReal.ofReal ((m : ℝ) * r_k ^ m) * ∫⁻ u in Ioc r_k (1 / 4),
        ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) * (μ (closedBall x u) / μ (closedBall x (r_k / 2)))) +
      ENNReal.ofReal (4 ^ m * r_k ^ m) * (μ (closedBall x (r_k / 2)))⁻¹ := fun x ↦ by
    have hmeas_ux : Measurable (fun u : ℝ ↦
        ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) * μ (closedBall x u)) :=
      ((measurable_id.pow_const _).ennreal_ofReal).mul (measurable_measure_prodMk_left (ν := μ)
        (isClosed_le (continuous_snd.dist continuous_const) continuous_fst).measurableSet)
    refine (ENNReal.div_le_div_right (hsplit_u x) _).trans ?_
    rw [ENNReal.add_div, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      mul_comm (μ _)⁻¹ (ENNReal.ofReal (4 ^ m * r_k ^ m)),
      mul_left_comm (μ _)⁻¹ (ENNReal.ofReal ((m : ℝ) * r_k ^ m)), ← lintegral_const_mul _ hmeas_ux]
    refine add_le_add (mul_le_mul' le_rfl
      (setLIntegral_mono' measurableSet_Ioc fun u _ ↦ ?_)) le_rfl
    rw [mul_left_comm, mul_comm (μ _)⁻¹, ← div_eq_mul_inv]
  have hmeas_xu : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ENNReal.ofReal (p.2 ^ (-((m : ℝ) + 1))) *
        (μ (closedBall p.1 p.2) / μ (closedBall p.1 (r_k / 2)))) :=
    ((measurable_snd.pow_const _).ennreal_ofReal).mul
      (hmeas_ball.div (hmeas_ball_r (r_k / 2) |>.comp measurable_fst))
  have hmeas_int_x : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ u in Ioc r_k (1 / 4), ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) *
        (μ (closedBall x u) / μ (closedBall x (r_k / 2)))) := hmeas_xu.lintegral_prod_right'
  have hmain_int : ∫⁻ x in K, ENNReal.ofReal ((m : ℝ) * r_k ^ m) *
        (∫⁻ u in Ioc r_k (1 / 4), ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) *
          (μ (closedBall x u) / μ (closedBall x (r_k / 2)))) ∂μ ≤
      ENNReal.ofReal (A_main * (k : ℝ)) := by
    let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ≥0∞ := fun x u ↦
      ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) * (μ (closedBall x u) / μ (closedBall x (r_k / 2)))
    have hmeas_u_rhs : Measurable (fun u : ℝ ↦ ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) *
        ENNReal.ofReal (C ^ 4 * 48 ^ s * (u / (r_k / 2)) ^ s)) :=
      ((measurable_id.pow_const _).ennreal_ofReal).mul
        ((measurable_const.mul ((measurable_id.div_const _).pow_const _)).ennreal_ofReal)
    calc ∫⁻ x in K, ENNReal.ofReal ((m : ℝ) * r_k ^ m) * (∫⁻ u in Ioc r_k (1 / 4), g x u) ∂μ
        = ENNReal.ofReal ((m : ℝ) * r_k ^ m) *
            ∫⁻ x in K, (∫⁻ u in Ioc r_k (1 / 4), g x u) ∂μ := lintegral_const_mul _ hmeas_int_x
      _ = ENNReal.ofReal ((m : ℝ) * r_k ^ m) * ∫⁻ u in Ioc r_k (1 / 4), (∫⁻ x in K, g x u ∂μ) := by
          rw [lintegral_lintegral_swap (μ := μ.restrict K) (ν := volume.restrict (Ioc r_k (1 / 4)))
            (show AEMeasurable (Function.uncurry g) _ from hmeas_xu.aemeasurable)]
      _ ≤ ENNReal.ofReal ((m : ℝ) * r_k ^ m) * ∫⁻ u in Ioc r_k (1 / 4),
            ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) *
              ENNReal.ofReal (C ^ 4 * 48 ^ s * (u / (r_k / 2)) ^ s) := by
          refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_)
          rw [lintegral_const_mul _ (show Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
            μ (closedBall x u) / μ (closedBall x (r_k / 2))) from
            (hmeas_ball_r u).div (hmeas_ball_r (r_k / 2)))]
          exact mul_le_mul' le_rfl (lintegral_div_measure_closedBall_le μ hK hKE hC0 hη hcthick
            (half_pos hrk_pos) (by linarith [hu.1]) hu.2)
      _ = ∫⁻ u in Ioc r_k (1 / 4), ENNReal.ofReal ((m : ℝ) * r_k ^ m) *
            (ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) *
              ENNReal.ofReal (C ^ 4 * 48 ^ s * (u / (r_k / 2)) ^ s)) :=
          (lintegral_const_mul _ hmeas_u_rhs).symm
      _ ≤ ∫⁻ u in Ioc r_k (1 / 4), ENNReal.ofReal A_main * ENNReal.ofReal u⁻¹ := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
          have hu0 : 0 < u := hrk_pos.trans hu.1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hu_split : u ^ (-((m : ℝ) + 1)) = u ^ (-(m : ℝ)) * u⁻¹ := by
            rw [show -((m : ℝ) + 1) = -(m : ℝ) + (-1) by ring, Real.rpow_add hu0,
              Real.rpow_neg_one]
          have hdiv_rpow : (u / (r_k / 2)) ^ s = u ^ s * r_k ^ (-s) * 2 ^ s := by
            rw [Real.div_rpow hu0.le (half_pos hrk_pos).le, Real.div_rpow hrk_pos.le zero_le_two,
              div_div_eq_mul_div, div_eq_mul_inv, Real.rpow_neg hrk_pos.le]; ring
          have h48_2 : (48 : ℝ) ^ s * (2 : ℝ) ^ s = 96 ^ s := by
            rw [← Real.mul_rpow (by norm_num) zero_le_two]; norm_num
          have hr_u_pow : r_k ^ (m : ℕ) * r_k ^ (-s) * (u ^ (-(m : ℝ)) * u ^ s) =
              (r_k / u) ^ ((m : ℝ) - s) := by
            rw [← Real.rpow_natCast r_k m, ← Real.rpow_add hrk_pos, ← sub_eq_add_neg,
              ← Real.rpow_add hu0, show -(m : ℝ) + s = -((m : ℝ) - s) by ring,
              Real.rpow_neg hu0.le, ← div_eq_mul_inv, ← Real.div_rpow hrk_pos.le hu0.le]
          have hr_u_le : (r_k / u) ^ ((m : ℝ) - s) ≤ 1 := Real.rpow_le_one
            (div_nonneg hrk_pos.le hu0.le) ((div_le_one hu0).mpr hu.1.le) (sub_nonneg.mpr hsm)
          calc (m : ℝ) * r_k ^ m * (u ^ (-((m : ℝ) + 1)) * (C ^ 4 * 48 ^ s * (u / (r_k / 2)) ^ s))
              = (m : ℝ) * C ^ 4 * (48 ^ s * 2 ^ s) *
                  (r_k ^ m * r_k ^ (-s) * (u ^ (-(m : ℝ)) * u ^ s)) * u⁻¹ := by
                rw [hu_split, hdiv_rpow]; ring
            _ = A_main * (r_k / u) ^ ((m : ℝ) - s) * u⁻¹ := by rw [h48_2, hr_u_pow]
            _ ≤ A_main * 1 * u⁻¹ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hr_u_le (by positivity)) (inv_nonneg.mpr hu0.le)
            _ = A_main * u⁻¹ := by ring
      _ = ENNReal.ofReal A_main * ∫⁻ u in Ioc r_k (1 / 4), ENNReal.ofReal u⁻¹ :=
          lintegral_const_mul _ measurable_id.inv.ennreal_ofReal
      _ ≤ ENNReal.ofReal A_main * (k : ℝ≥0∞) := mul_le_mul' le_rfl (lintegral_Ioc_inv_le_natCast k)
      _ = ENNReal.ofReal (A_main * (k : ℝ)) := by
          rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (by positivity)]
  have htail_int : ∫⁻ x in K, ENNReal.ofReal (4 ^ m * r_k ^ m) *
        (μ (closedBall x (r_k / 2)))⁻¹ ∂μ ≤ ENNReal.ofReal A_tail := by
    have hmeas_inv : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (μ (closedBall x (r_k / 2)))⁻¹) := (hmeas_ball_r (r_k / 2)).inv
    rw [lintegral_const_mul _ hmeas_inv]
    calc ENNReal.ofReal (4 ^ m * r_k ^ m) * ∫⁻ x in K, (μ (closedBall x (r_k / 2)))⁻¹ ∂μ
        ≤ ENNReal.ofReal (4 ^ m * r_k ^ m) * ENNReal.ofReal (Mη * C * 4 ^ s * (r_k / 2) ^ (-s)) :=
          mul_le_mul' le_rfl (lintegral_inv_measure_closedBall_le μ hK hKE hC0 hη hcthick
            (half_pos hrk_pos) (by linarith))
      _ = ENNReal.ofReal (4 ^ m * Mη * C * 8 ^ s * r_k ^ ((m : ℝ) - s)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have h48 : (4 : ℝ) ^ s * (2 : ℝ) ^ s = 8 ^ s := by
            rw [← Real.mul_rpow (by norm_num) zero_le_two]; norm_num
          rw [Real.rpow_neg (by positivity), Real.div_rpow hrk_pos.le zero_le_two, inv_div,
            Real.rpow_sub hrk_pos, Real.rpow_natCast, ← h48]; ring
      _ ≤ ENNReal.ofReal A_tail := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one hrk_pos.le (by linarith) (sub_nonneg.mpr hsm)))
  calc ∫⁻ x in K, ENNReal.ofReal (radialConv μ m r_k x) / μ (closedBall x (r_k / 2)) ∂μ
      ≤ ∫⁻ x in K, (ENNReal.ofReal ((m : ℝ) * r_k ^ m) *
          (∫⁻ u in Ioc r_k (1 / 4), ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) *
            (μ (closedBall x u) / μ (closedBall x (r_k / 2))))) +
          ENNReal.ofReal (4 ^ m * r_k ^ m) * (μ (closedBall x (r_k / 2)))⁻¹ ∂μ :=
        lintegral_mono hpt_div
    _ = (∫⁻ x in K, ENNReal.ofReal ((m : ℝ) * r_k ^ m) *
          (∫⁻ u in Ioc r_k (1 / 4), ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) *
            (μ (closedBall x u) / μ (closedBall x (r_k / 2)))) ∂μ) +
        (∫⁻ x in K, ENNReal.ofReal (4 ^ m * r_k ^ m) * (μ (closedBall x (r_k / 2)))⁻¹ ∂μ) :=
        lintegral_add_left (measurable_const.mul hmeas_int_x) _
    _ ≤ ENNReal.ofReal (A_main * (k : ℝ)) + ENNReal.ofReal A_tail := add_le_add hmain_int htail_int
    _ ≤ ENNReal.ofReal ((A_main + A_tail) * ((k : ℝ) + 1)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by
          nlinarith [show (0 : ℝ) ≤ A_main from by positivity,
            show (0 : ℝ) ≤ A_tail from by positivity,
            show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])

/-- **Lemma 4.2 (2) (O'Neil Lemma 5.8)** (`main.tex:1120-1133`, `0 ≤ s ≤ m`). -/
theorem ae_radialConv_le_rpow_mul_measure_closedBall {n m : ℕ} (hm : 0 < m) (_hmn : m ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hK : IsCompact (Measure.support μ)) {s : ℝ} (_hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E : Set (EuclideanSpace ℝ (Fin n)), Measure.support μ ⊆ E ∧ IsAhlforsRegularSet s E)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ c > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      radialConv μ m r x ≤ c * r ^ (-ε) * μ.real (Metric.closedBall x r) := by
  let K := Measure.support μ
  obtain ⟨E, hKE, hE_reg⟩ := hE
  rw [isAhlforsRegularSet_iff] at hE_reg
  obtain ⟨_, η, C, hC1, _, hη⟩ := hE_reg
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  obtain ⟨Mη, hMη_pos, hcthick⟩ := exists_cthickening_bound hK hKE hη
  have hμ_supp : μ.restrict K = μ :=
    Measure.restrict_eq_self_of_ae_mem (eventually_mem_set.mpr Measure.support_mem_ae)
  let r_ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k + 2 : ℝ))
  let A : ℝ := (m : ℝ) * C ^ 4 * 96 ^ s + 4 ^ m * Mη * C * 8 ^ s
  have hmeas_ball : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ μ (closedBall p.1 p.2)) :=
    measurable_measure_prodMk_left (ν := μ) (isClosed_le
      (continuous_snd.dist (continuous_fst.comp continuous_fst))
      (continuous_snd.comp continuous_fst)).measurableSet
  have hmeas_ball_r : ∀ r : ℝ, Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ μ (closedBall x r)) :=
    fun r ↦ measurable_measure_prodMk_left (ν := μ)
      (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hmeas_k : ∀ k : ℕ, Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (radialConv μ m (r_ k) x) / μ (closedBall x (r_ k / 2))) := fun k ↦ by
    have hrc_meas : Measurable (radialConv μ m (r_ k)) := by
      have hint : StronglyMeasurable (fun x ↦ ∫ y, radialKernel m (r_ k) (x - y) ∂μ) :=
        ((measurable_radialKernel m (r_ k)).comp
          (continuous_fst.sub continuous_snd).measurable).stronglyMeasurable.integral_prod_right'
      rw [show radialConv μ m (r_ k) = fun x ↦ ∫ y, radialKernel m (r_ k) (x - y) ∂μ from
        funext fun x ↦ radialConv_def _ _ _ _]
      exact hint.measurable
    exact hrc_meas.ennreal_ofReal.div (hmeas_ball_r (r_ k / 2))
  let q : ℝ := (2 : ℝ) ^ (-ε)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε)
  have hmeas_q : ∀ k : ℕ, Measurable (fun x ↦ ENNReal.ofReal (q ^ k) *
      (ENNReal.ofReal (radialConv μ m (r_ k) x) / μ (closedBall x (r_ k / 2)))) :=
    fun k ↦ measurable_const.mul (hmeas_k k)
  have htsum_lt : ∫⁻ x in K, ∑' k : ℕ, ENNReal.ofReal (q ^ k) *
      (ENNReal.ofReal (radialConv μ m (r_ k) x) / μ (closedBall x (r_ k / 2))) ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hmeas_q k).aemeasurable]
    calc ∑' k : ℕ, ∫⁻ x in K, ENNReal.ofReal (q ^ k) *
          (ENNReal.ofReal (radialConv μ m (r_ k) x) / μ (closedBall x (r_ k / 2))) ∂μ
        = ∑' k : ℕ, ENNReal.ofReal (q ^ k) * ∫⁻ x in K,
            ENNReal.ofReal (radialConv μ m (r_ k) x) / μ (closedBall x (r_ k / 2)) ∂μ :=
          tsum_congr fun k ↦ lintegral_const_mul _ (hmeas_k k)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (A * ((k : ℝ) + 1) * q ^ k) := tsum_le_tsum fun k ↦ by
          refine (mul_le_mul' le_rfl (lintegral_radialConv_div_le hm μ hK hKE hsm hC0 hMη_pos hη
            hcthick hmeas_ball hmeas_ball_r k)).trans_eq ?_
          rw [← ENNReal.ofReal_mul (pow_nonneg hq_pos.le k)]; congr 1; ring
      _ < ⊤ := by
          have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 1 * q ^ k) :=
            summable_pow_mul_geometric_of_norm_lt_one 1
              (by simpa [Real.norm_of_nonneg hq_pos.le] using hq_lt)
          have hsum : Summable (fun k : ℕ ↦ A * ((k : ℝ) + 1) * q ^ k) := by
            simpa [mul_add, add_mul, mul_assoc] using
              (hs1.add (summable_geometric_of_lt_one hq_pos.le hq_lt)).mul_left A
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
          exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x ∂μ, ∑' k : ℕ, ENNReal.ofReal (q ^ k) *
      (ENNReal.ofReal (radialConv μ m (r_ k) x) / μ (closedBall x (r_ k / 2))) < ⊤ := by
    have h := ae_lt_top (Measurable.tsum hmeas_q) htsum_lt.ne; rwa [hμ_supp] at h
  filter_upwards [hae_fin, Measure.support_mem_ae] with x hx_top hxK
  let c : ℝ := (∑' k : ℕ, ENNReal.ofReal (q ^ k) *
    (ENNReal.ofReal (radialConv μ m (r_ k) x) / μ (closedBall x (r_ k / 2)))).toReal + 1
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) fun r hr ↦ ?_⟩
  have hex : ∃ k : ℕ, r_ (k + 1) < r := by
    have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 3)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 3)
    obtain ⟨k, hk⟩ := ((tendsto_order.mp hpow).2 r hr.1).exists
    refine ⟨k, lt_of_eq_of_lt ?_ hk⟩
    dsimp [r_]; push_cast
    rw [show -((k : ℝ) + 1 + 2) = -((k + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
  classical
  let k := Nat.find hex
  have hk_low : r_ (k + 1) < r := Nat.find_spec hex
  have hk_up : r ≤ r_ k := by
    cases hk0 : k with
    | zero => simpa [r_, show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num] using hr.2.le
    | succ k' => simpa using le_of_not_gt (Nat.find_min hex (show k' < k by omega))
  have hrk_pos : 0 < r_ k := Real.rpow_pos_of_pos zero_lt_two _
  have hrk_ball_pos : μ (closedBall x (r_ k / 2)) ≠ 0 :=
    ((Measure.mem_support_iff_forall x).mp hxK _ (closedBall_mem_nhds x (half_pos hrk_pos))).ne'
  have hterm : ENNReal.ofReal (q ^ k) *
      (ENNReal.ofReal (radialConv μ m (r_ k) x) / μ (closedBall x (r_ k / 2))) ≤
      ENNReal.ofReal c := by
    refine (le_tsum (f := fun k ↦ ENNReal.ofReal (q ^ k) *
      (ENNReal.ofReal (radialConv μ m (r_ k) x) / μ (closedBall x (r_ k / 2)))) k).trans ?_
    rw [← ENNReal.ofReal_toReal hx_top.ne]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmul : ENNReal.ofReal (q ^ k * radialConv μ m (r_ k) x) ≤
      ENNReal.ofReal c * μ (closedBall x (r_ k / 2)) := by
    rw [ENNReal.ofReal_mul (pow_nonneg hq_pos.le k)]
    rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv] at hterm
    exact (ENNReal.div_le_iff hrk_ball_pos (measure_ne_top μ _)).mp hterm
  have hreal : q ^ k * radialConv μ m (r_ k) x ≤ c * μ.real (closedBall x (r_ k / 2)) := by
    rw [measureReal_def]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_mul hc_pos.le] at hmul
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc_pos.le ENNReal.toReal_nonneg)).mp hmul
  have hq_inv : (q ^ k)⁻¹ ≤ r ^ (-ε) := by
    have h1 : (q ^ k)⁻¹ = (2 : ℝ) ^ ((k : ℝ) * ε) := by
      dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_lt_two.le,
        ← Real.rpow_neg zero_lt_two.le]; congr 1; ring
    have h2 : (2 : ℝ) ^ ((k : ℝ) * ε) ≤ (r_ k) ^ (-ε) := by
      dsimp [r_]
      rw [← Real.rpow_mul zero_lt_two.le, show -((k : ℝ) + 2) * (-ε) = ((k : ℝ) + 2) * ε by ring]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    exact h1.le.trans (h2.trans (Real.rpow_le_rpow_of_nonpos hr.1 hk_up (neg_nonpos.mpr hε.le)))
  have hhalf_eq : r_ (k + 1) = r_ k / 2 := by
    dsimp [r_]; push_cast
    rw [show -((k : ℝ) + 1 + 2) = -((k : ℝ) + 2) - 1 by ring, Real.rpow_sub zero_lt_two,
      Real.rpow_one]
  calc radialConv μ m r x ≤ radialConv μ m (r_ k) x := radialConv_mono μ m hr.1.le hk_up x
    _ = (q ^ k)⁻¹ * (q ^ k * radialConv μ m (r_ k) x) := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hq_pos.ne'), one_mul]
    _ ≤ (q ^ k)⁻¹ * (c * μ.real (closedBall x (r_ k / 2))) :=
        mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr (pow_nonneg hq_pos.le k))
    _ ≤ r ^ (-ε) * (c * μ.real (closedBall x r)) := by
        refine mul_le_mul hq_inv (mul_le_mul_of_nonneg_left (measureReal_mono
          (closedBall_subset_closedBall (hhalf_eq ▸ hk_low).le)) hc_pos.le)
          (mul_nonneg hc_pos.le measureReal_nonneg) (Real.rpow_nonneg hr.1.le _)
    _ = c * r ^ (-ε) * μ.real (closedBall x r) := by ring

end ConvolutionDecay

end Papers.arxiv_1806_04636

end
