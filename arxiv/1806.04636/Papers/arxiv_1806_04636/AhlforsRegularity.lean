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

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import Papers.arxiv_1806_04636.ProjectionMeasure

import PaperLib.MeasureTheory.Geometric.SubspaceBall

/-!
# Ahlfors Regularity, Lower Convolution Bound, and Closed-Ball Upper Bound

Formalization of Lemma 4.1, Definition 4.1 (`IsAhlforsRegularSet`), bridges to
`MeasureTheory.IsUnifLocAhlforsRegularOn` and `MeasureTheory.IsAhlforsDavidRegularSet`, concrete
witnesses (`Set.univ`, unit segment, singleton), and Lemma 4.2 (1) from Bilel Selmi,
*Multifractal dimensions for projections of measures* (`arXiv:1806.04636v2`,
`main.tex`, lines 1094–1119), proved under standard Lean axioms.

## Source correspondence

- Lemma 4.1 (`main.tex:1094-1101`): `exists_pos_mul_rpow_le_radialConv_Ioo`,
  `exists_pos_mul_rpow_le_radialConv`.
- Definition 4.1 (`main.tex:1102-1111`): `IsAhlforsRegularSet`, with bridges to
  `MeasureTheory.IsAhlforsRegularUpTo`, `MeasureTheory.IsUnifLocAhlforsRegularOn`, and
  `MeasureTheory.IsAhlforsDavidRegularSet`.
- Lemma 4.2 (1) (`main.tex:1113-1119`): `measure_closedBall_le_radialConv`.

## Formalization notes

None.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1806_04636

section AhlforsRegularity

/-- **Lemma 4.1** (`main.tex:1094-1101`, explicit radius interval): lower bound on
the radial convolution at small radii. -/
theorem exists_pos_mul_rpow_le_radialConv_Ioo {n m : ℕ} (_hm1 : 1 ≤ m) (_hm : m ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hK : IsCompact (Measure.support μ)) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ c > 0, ∃ r₀ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₀, c * r ^ m ≤ radialConv μ m r x := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcomp : μ (Metric.closedBall x R₀)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr
      (hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))))
      Measure.measure_compl_support
  have hμB : μ.real (Metric.closedBall x R₀) = 1 := by
    rw [Measure.real, (prob_compl_eq_zero_iff measurableSet_closedBall).mp hcomp]; simp
  refine ⟨R₀⁻¹ ^ m, by positivity, R₀, hR₀_pos, fun r hr ↦ ?_⟩
  have hle : ∀ y, (Metric.closedBall x R₀).indicator (fun _ ↦ (r / R₀) ^ m) y ≤
      radialKernel m r (x - y) := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall x R₀
    · simp only [Set.indicator_of_mem hy]
      have hxy : ‖x - y‖ ≤ R₀ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
      rw [radialKernel_def]; split_ifs with h
      · exact pow_le_one₀ (div_nonneg hr.1.le hR₀_pos.le) ((div_le_one hR₀_pos).mpr hr.2.le)
      · exact pow_le_pow_left₀ (div_nonneg hr.1.le hR₀_pos.le)
          (div_le_div_of_nonneg_left hr.1.le (lt_of_lt_of_le hr.1 (lt_of_not_ge h).le) hxy) m
    · simp only [Set.indicator_of_notMem hy]; exact radialKernel_nonneg m hr.1.le (x - y)
  calc R₀⁻¹ ^ m * r ^ m = (r / R₀) ^ m * μ.real (Metric.closedBall x R₀) := by
        rw [hμB, mul_one, div_eq_inv_mul, mul_pow]
    _ = ∫ y, (Metric.closedBall x R₀).indicator (fun _ ↦ (r / R₀) ^ m) y ∂μ := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ radialConv μ m r x := by
        rw [radialConv_def]
        exact integral_mono ((integrable_const _).indicator measurableSet_closedBall)
          (integrable_radialKernel_sub μ m hr.1.le x) hle

/-- **Lemma 4.1** (`main.tex:1094-1101`, `𝓝[>] 0` filter form): lower bound on the
radial convolution near zero. -/
theorem exists_pos_mul_rpow_le_radialConv {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hK : IsCompact (Measure.support μ)) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ c > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ m ≤ radialConv μ m r x := by
  obtain ⟨c, hc, r₀, hr₀, h⟩ := exists_pos_mul_rpow_le_radialConv_Ioo hm1 hm μ hK x
  exact ⟨c, hc, Filter.mem_of_superset (Ioo_mem_nhdsGT hr₀) h⟩

/-- **Definition 4.1** (`main.tex:1102-1111`): a closed set `E ⊆ ℝⁿ` is `s`-Ahlfors regular if
there exists a Borel measure `η` with `η(E) > 0` and a constant `C ≥ 1` such that
`C⁻¹ r^s ≤ η(B(x, r)) ≤ C r^s` for all `x ∈ E` and `0 < r ≤ 1`. -/
def IsAhlforsRegularSet {n : ℕ} (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsClosed E ∧ ∃ (η : Measure (EuclideanSpace ℝ (Fin n))) (C : ℝ),
    1 ≤ C ∧ 0 < η E ∧ ∀ x ∈ E, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (C⁻¹ * r ^ s) ≤ η (Metric.closedBall x r) ∧
        η (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)

theorem isAhlforsRegularSet_def {n : ℕ} (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsAhlforsRegularSet s E = (IsClosed E ∧ ∃ (η : Measure (EuclideanSpace ℝ (Fin n))) (C : ℝ),
      1 ≤ C ∧ 0 < η E ∧ ∀ x ∈ E, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (C⁻¹ * r ^ s) ≤ η (Metric.closedBall x r) ∧
          η (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)) := by rfl

@[simp, grind =]
theorem isAhlforsRegularSet_iff {n : ℕ} {s : ℝ} {E : Set (EuclideanSpace ℝ (Fin n))} :
    IsAhlforsRegularSet s E ↔ IsClosed E ∧ ∃ (η : Measure (EuclideanSpace ℝ (Fin n))) (C : ℝ),
      1 ≤ C ∧ 0 < η E ∧ ∀ x ∈ E, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (C⁻¹ * r ^ s) ≤ η (Metric.closedBall x r) ∧
          η (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s) := by rfl

theorem isAhlforsRegularSet_iff_toReal {n : ℕ} {s : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} :
    IsAhlforsRegularSet s E ↔ IsClosed E ∧ ∃ (η : Measure (EuclideanSpace ℝ (Fin n))) (C : ℝ),
      1 ≤ C ∧ 0 < η E ∧ ∀ x ∈ E, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        η (Metric.closedBall x r) ≠ ⊤ ∧
          C⁻¹ * r ^ s ≤ η.real (Metric.closedBall x r) ∧
          η.real (Metric.closedBall x r) ≤ C * r ^ s := by
  refine and_congr_right fun _ ↦ exists_congr fun η ↦ exists_congr fun C ↦
    and_congr_right fun hC ↦ and_congr_right fun _ ↦ forall₄_congr fun x _ r hr ↦ ?_
  have hnn : 0 ≤ C * r ^ s := mul_nonneg (zero_lt_one.trans_le hC).le (Real.rpow_nonneg hr.1.le s)
  constructor
  · rintro ⟨h1, h2⟩
    have htop : η (Metric.closedBall x r) ≠ ⊤ := (h2.trans_lt ENNReal.ofReal_lt_top).ne
    exact ⟨htop, (ENNReal.ofReal_le_iff_le_toReal htop).mp h1,
      (ENNReal.le_ofReal_iff_toReal_le htop hnn).mp h2⟩
  · rintro ⟨htop, h1, h2⟩
    exact ⟨(ENNReal.ofReal_le_iff_le_toReal htop).mpr h1,
      (ENNReal.le_ofReal_iff_toReal_le htop hnn).mpr h2⟩

theorem IsAhlforsRegularSet.isClosed {n : ℕ} {s : ℝ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsAhlforsRegularSet s E) : IsClosed E := h.1

theorem IsAhlforsRegularSet.nonempty {n : ℕ} {s : ℝ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsAhlforsRegularSet s E) : E.Nonempty := by
  rcases h with ⟨_, η, _, _, hη, _⟩
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty] at hη
  exact lt_irrefl 0 hη

theorem IsAhlforsRegularSet.nonneg {n : ℕ} {s : ℝ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsAhlforsRegularSet s E) : 0 ≤ s := by
  obtain ⟨x, hx⟩ := h.nonempty
  rcases h with ⟨_, η, C, hC, _, hbounds⟩
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  by_contra hs; push Not at hs
  let r : ℝ := (C ^ 2 + 1) ^ s⁻¹
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr_le : r ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (inv_nonpos.mpr hs.le)
  have hlow := (hbounds x hx r ⟨hr_pos, hr_le⟩).1
  have hup := (hbounds x hx 1 ⟨zero_lt_one, le_rfl⟩).2
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0.le (by positivity))).mp
    ((hlow.trans (measure_mono (Metric.closedBall_subset_closedBall hr_le))).trans hup)
  have hrs : r ^ s = C ^ 2 + 1 := by
    dsimp [r]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hs.ne, Real.rpow_one]
  rw [Real.one_rpow, mul_one, hrs] at hreal
  have h1 : C ^ 2 + 1 ≤ C ^ 2 := by
    calc C ^ 2 + 1 = C * (C⁻¹ * (C ^ 2 + 1)) := by field_simp [hC0.ne']
      _ ≤ C * C := mul_le_mul_of_nonneg_left hreal hC0.le
      _ = C ^ 2 := (sq C).symm
  linarith

section PaperLibBridge

private lemma measure_inter_closedBall_eq_of_restrict_eq {n : ℕ}
    {η : Measure (EuclideanSpace ℝ (Fin n))} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hsupp : η.restrict E = η) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    η (E ∩ Metric.closedBall x r) = η (Metric.closedBall x r) := by
  calc η (E ∩ Metric.closedBall x r) = η (Metric.closedBall x r ∩ E) := by rw [inter_comm]
    _ = (η.restrict E) (Metric.closedBall x r) :=
        (Measure.restrict_apply measurableSet_closedBall).symm
    _ = η (Metric.closedBall x r) := by rw [hsupp]

/-- An Ahlfors regular set whose witness measure is supported on `E` satisfies
`MeasureTheory.IsAhlforsRegularUpTo` up to scale `1`. -/
theorem IsAhlforsRegularSet.isAhlforsRegularUpTo_of_restrict_eq {n : ℕ} {s : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsAhlforsRegularSet s E) :
    ∃ (η : Measure (EuclideanSpace ℝ (Fin n))) (C : ℝ), 1 ≤ C ∧ 0 < η E ∧
      (η.restrict E = η → MeasureTheory.IsAhlforsRegularUpTo η s C⁻¹ C 1 E) := by
  have hs : 0 ≤ s := hE.nonneg
  rcases hE with ⟨_, η, C, hC, hη_pos, hbounds⟩
  refine ⟨η, C, hC, hη_pos, fun hsupp ↦ ?_⟩
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨hs, inv_pos.mpr hC0, hC0, zero_lt_one, fun x hx r hr hr1 ↦ ?_⟩
  have hr_le : r ≤ 1 :=
    (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa only [ENNReal.ofReal_one] using hr1.le)
  rw [measure_inter_closedBall_eq_of_restrict_eq hsupp]
  exact hbounds x hx r ⟨hr, hr_le⟩

/-- An Ahlfors regular set whose witness measure is supported on `E` satisfies
`MeasureTheory.IsUnifLocAhlforsRegularOn` and `MeasureTheory.IsAhlforsDavidRegularSet`. -/
theorem isAhlforsDavidRegularSet_of_isAhlforsRegularSet_of_restrict_eq {n : ℕ} {s : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {η : Measure (EuclideanSpace ℝ (Fin n))} {C : ℝ}
    (hs : 0 ≤ s) (hC : 1 ≤ C) (hsupp : η.restrict E = η)
    (hbounds : ∀ x ∈ E, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (C⁻¹ * r ^ s) ≤ η (Metric.closedBall x r) ∧
        η (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    MeasureTheory.IsUnifLocAhlforsRegularOn η s E ∧
      MeasureTheory.IsAhlforsDavidRegularSet s E := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hup : MeasureTheory.IsAhlforsRegularUpTo η s C⁻¹ C 1 E := by
    refine ⟨hs, inv_pos.mpr hC0, hC0, zero_lt_one, fun x hx r hr hr1 ↦ ?_⟩
    have hr_le : r ≤ 1 :=
      (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
        (by simpa only [ENNReal.ofReal_one] using hr1.le)
    rw [measure_inter_closedBall_eq_of_restrict_eq hsupp]
    exact hbounds x hx r ⟨hr, hr_le⟩
  exact ⟨hup.isUnifLocAhlforsRegularOn, hup.isUnifLocAhlforsRegularOn.isAhlforsDavidRegularSet⟩

/-- Any bounded nonempty Ahlfors regular set whose witness measure is supported on `E` has
matching Hausdorff, packing, upper box, and Assouad dimension equal to `s`. -/
theorem IsAhlforsRegularSet.dimensions_eq_of_isBounded_of_restrict_eq {n : ℕ} {s : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {η : Measure (EuclideanSpace ℝ (Fin n))} {C : ℝ}
    (hs : 0 ≤ s) (hC : 1 ≤ C) (hsupp : η.restrict E = η)
    (hbounds : ∀ x ∈ E, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (C⁻¹ * r ^ s) ≤ η (Metric.closedBall x r) ∧
        η (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s))
    (hE_ne : E.Nonempty) (hbdd : Bornology.IsBounded E) :
    dimH E = ENNReal.ofReal s ∧ Metric.packingDim E = ENNReal.ofReal s ∧
      Metric.upperBoxDim E = ENNReal.ofReal s ∧ Metric.assouadDim E = ENNReal.ofReal s :=
  (isAhlforsDavidRegularSet_of_isAhlforsRegularSet_of_restrict_eq
    hs hC hsupp hbounds).2.dimensions_eq_of_isBounded hE_ne hbdd

/-- Bridge from `MeasureTheory.IsAhlforsRegularUpTo` to `IsAhlforsRegularSet` when `E` is closed,
has positive `η`-measure, `η` is supported on `E`, and unit balls centered in `E` have uniformly
bounded `η`-measure. -/
theorem isAhlforsRegularSet_of_isAhlforsRegularUpTo {n : ℕ}
    {η : Measure (EuclideanSpace ℝ (Fin n))} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE_closed : IsClosed E)
    (hreg : MeasureTheory.IsAhlforsRegularUpTo η s c₁ c₂ R₀ E)
    (hη_pos : 0 < η E) (hsupp : η.restrict E = η)
    (hup1 : ∃ M : ℝ, ∀ x ∈ E, η (Metric.closedBall x 1) ≤ ENNReal.ofReal M) :
    IsAhlforsRegularSet s E := by
  obtain ⟨M, hM⟩ := hup1
  have hs : 0 ≤ s := hreg.nonneg_dim
  have hc₁ : 0 < c₁ := hreg.c₁_pos
  have hc₂ : 0 < c₂ := hreg.c₂_pos
  have hR₀ : 0 < R₀ := hreg.R₀_pos
  obtain ⟨r₀, -, hr₀_pos_en, hr₀_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_min hR₀ one_pos)
  have hr₀_pos : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀_pos_en
  have hr₀_R₀ : ENNReal.ofReal r₀ < R₀ := hr₀_lt.trans_le (min_le_left _ _)
  have hr₀_lt_one : r₀ < 1 := by
    have h1 : ENNReal.ofReal r₀ < ENNReal.ofReal 1 := by
      simpa only [ENNReal.ofReal_one] using hr₀_lt.trans_le (min_le_right _ _)
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp h1
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C : ℝ := max 1 (max c₁⁻¹ (max c₂ (max (c₁⁻¹ * r₀ ^ (-s)) (M' * r₀ ^ (-s)))))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨hE_closed, η, C, hC1, hη_pos, fun x hx r hr ↦ ?_⟩
  by_cases hrr₀ : r ≤ r₀
  · have hrR₀ : ENNReal.ofReal r < R₀ := (ENNReal.ofReal_le_ofReal hrr₀).trans_lt hr₀_R₀
    have hlow := hreg.le_measure_inter_closedBall hx hr.1 hrR₀
    have hup := hreg.measure_inter_closedBall_le hx hr.1 hrR₀
    rw [measure_inter_closedBall_eq_of_restrict_eq hsupp] at hlow hup
    have hc₁_le : C⁻¹ ≤ c₁ := inv_le_of_inv_le₀ hc₁
      ((le_max_left _ _).trans (le_max_right _ _))
    have hc₂_le : c₂ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc₁_le
        (Real.rpow_nonneg hr.1.le s))).trans hlow,
      hup.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc₂_le
        (Real.rpow_nonneg hr.1.le s)))⟩
  · push Not at hrr₀
    have hC_low : C⁻¹ ≤ c₁ * r₀ ^ s := by
      have h1 : c₁⁻¹ * r₀ ^ (-s) ≤ C :=
        (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      have hpos : 0 < c₁ * r₀ ^ s := mul_pos hc₁ (Real.rpow_pos_of_pos hr₀_pos s)
      have hinv : (c₁ * r₀ ^ s)⁻¹ = c₁⁻¹ * r₀ ^ (-s) := by
        rw [mul_inv, Real.rpow_neg hr₀_pos.le]
      exact inv_le_of_inv_le₀ hpos (hinv ▸ h1)
    have hlow : ENNReal.ofReal (C⁻¹ * r ^ s) ≤ η (Metric.closedBall x r) := by
      have hrs1 : r ^ s ≤ 1 := Real.rpow_le_one hr.1.le hr.2 hs
      have hle_real : C⁻¹ * r ^ s ≤ c₁ * r₀ ^ s :=
        (mul_le_mul_of_nonneg_left hrs1 (inv_nonneg.mpr hC_pos.le)).trans
          ((mul_one C⁻¹).symm ▸ hC_low)
      have hball0 := hreg.le_measure_inter_closedBall hx hr₀_pos hr₀_R₀
      rw [measure_inter_closedBall_eq_of_restrict_eq hsupp] at hball0
      exact ((ENNReal.ofReal_le_ofReal hle_real).trans hball0).trans
        (measure_mono (Metric.closedBall_subset_closedBall hrr₀.le))
    have hup : η (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s) := by
      have hC_up : M' * r₀ ^ (-s) ≤ C :=
        (le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      have hr₀_le_r : r₀ ^ s ≤ r ^ s := Real.rpow_le_rpow hr₀_pos.le hrr₀.le hs
      have h1_le : 1 ≤ r₀ ^ (-s) * r ^ s := by
        rw [Real.rpow_neg hr₀_pos.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hr₀_pos s)]
        exact hr₀_le_r
      have hle_real : M' ≤ C * r ^ s := calc
        M' = M' * 1 := (mul_one M').symm
        _ ≤ M' * (r₀ ^ (-s) * r ^ s) := mul_le_mul_of_nonneg_left h1_le hM'_pos.le
        _ = (M' * r₀ ^ (-s)) * r ^ s := by ring
        _ ≤ C * r ^ s := mul_le_mul_of_nonneg_right hC_up (Real.rpow_nonneg hr.1.le s)
      exact (measure_mono (Metric.closedBall_subset_closedBall hr.2)).trans
        ((hM x hx).trans ((ENNReal.ofReal_le_ofReal (le_max_left M 1)).trans
          (ENNReal.ofReal_le_ofReal hle_real)))
    exact ⟨hlow, hup⟩

/-- Bridge from `MeasureTheory.IsUnifLocAhlforsRegularOn` to `IsAhlforsRegularSet` when `E` is
closed, has positive `η`-measure, `η` is supported on `E`, and unit balls centered in `E` have
uniformly bounded `η`-measure. -/
theorem isAhlforsRegularSet_of_isUnifLocAhlforsRegularOn {n : ℕ}
    {η : Measure (EuclideanSpace ℝ (Fin n))} {s : ℝ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE_closed : IsClosed E) (hreg : MeasureTheory.IsUnifLocAhlforsRegularOn η s E)
    (hη_pos : 0 < η E) (hsupp : η.restrict E = η)
    (hup1 : ∃ M : ℝ, ∀ x ∈ E, η (Metric.closedBall x 1) ≤ ENNReal.ofReal M) :
    IsAhlforsRegularSet s E := by
  rcases hreg with ⟨c₁, c₂, R₀, h⟩
  exact isAhlforsRegularSet_of_isAhlforsRegularUpTo hE_closed h hη_pos hsupp hup1

/-- Any compact set `E` carrying a uniformly locally Ahlfors `s`-regular measure `η` supported on
`E` with `η(E) > 0` is `s`-Ahlfors regular (`IsAhlforsRegularSet s E`). -/
theorem isAhlforsRegularSet_of_isUnifLocAhlforsRegularOn_of_isCompact {n : ℕ}
    {η : Measure (EuclideanSpace ℝ (Fin n))} {s : ℝ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact E) (hreg : MeasureTheory.IsUnifLocAhlforsRegularOn η s E)
    (hη_pos : 0 < η E) (hsupp : η.restrict E = η) :
    IsAhlforsRegularSet s E := by
  rcases hreg with ⟨c₁, c₂, R₀, h⟩
  have hfin : η E < ⊤ := h.measure_lt_top_of_totallyBounded hK.totallyBounded
  refine isAhlforsRegularSet_of_isAhlforsRegularUpTo hK.isClosed h hη_pos hsupp
    ⟨η.real E, fun x _ ↦ ?_⟩
  rw [← measure_inter_closedBall_eq_of_restrict_eq hsupp, Measure.real,
    ENNReal.ofReal_toReal hfin.ne]
  exact measure_mono inter_subset_left

end PaperLibBridge

section Witnesses

/-- Every singleton `{x₀} ⊆ ℝⁿ` is `0`-Ahlfors regular. -/
theorem isAhlforsRegularSet_singleton {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsAhlforsRegularSet 0 ({x₀} : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨isClosed_singleton, Measure.dirac x₀, 1, le_rfl, by simp, fun x hx r hr ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hx with rfl
  simp [hr.1.le]

/-- Full space `ℝⁿ` is `n`-Ahlfors regular. -/
theorem isAhlforsRegularSet_univ (n : ℕ) :
    IsAhlforsRegularSet (n : ℝ) (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  let ω := EuclideanSpace.unitBallVolume n
  have hω : 0 < ω := EuclideanSpace.unitBallVolume_pos n
  let C : ℝ := max ω ω⁻¹
  have hC1 : 1 ≤ C := by
    by_cases h : 1 ≤ ω
    · exact h.trans (le_max_left _ _)
    · exact ((one_le_inv₀ hω).mpr (not_le.mp h).le).trans (le_max_right _ _)
  have hvol_pos : (0 : ℝ≥0∞) < volume (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
    (Metric.measure_closedBall_pos volume 0 one_pos).trans_le (measure_mono (subset_univ _))
  refine ⟨isClosed_univ, volume, C, hC1, hvol_pos, fun x _ r hr ↦ ?_⟩
  have hball : volume (Metric.closedBall x r) = ENNReal.ofReal (ω * r ^ (n : ℝ)) := by
    rw [Measure.addHaar_closedBall' volume x hr.1.le, finrank_euclideanSpace_fin,
      EuclideanSpace.volume_closedBall_eq_ofReal n zero_le_one, one_pow, mul_one,
      ← ENNReal.ofReal_mul (pow_nonneg hr.1.le _), Real.rpow_natCast, mul_comm]
  rw [hball]
  exact ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (inv_le_of_inv_le₀ hω (le_max_right _ _)) (Real.rpow_nonneg hr.1.le _)),
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hr.1.le _))⟩

/-- The unit coordinate segment `[0, 1] × {0}^{n-1} ⊆ ℝⁿ` (`n ≥ 1`) is `1`-Ahlfors regular. -/
theorem isAhlforsRegularSet_unitSegment {n : ℕ} (hn : 1 ≤ n) :
    IsAhlforsRegularSet 1 {x : EuclideanSpace ℝ (Fin n) |
      x.ofLp ⟨0, hn⟩ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i : Fin n, i.1 ≠ 0 → x.ofLp i = 0} := by
  let E : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x.ofLp ⟨0, hn⟩ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i : Fin n, i.1 ≠ 0 → x.ofLp i = 0}
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hE_eq : E = ((fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⟨0, hn⟩) ⁻¹' Set.Icc 0 1) ∩
      ⋂ i : Fin n, ⋂ (_ : i.1 ≠ 0), {x : EuclideanSpace ℝ (Fin n) | x.ofLp i = 0} := by
    ext x; simp [E]
  have hE_closed : IsClosed E := by
    rw [hE_eq]
    exact (isClosed_Icc.preimage
        ((continuous_apply ⟨0, hn⟩).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)))).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)))
          continuous_const)
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ t • e₀
  have hφ_cont : Continuous φ := continuous_id.smul continuous_const
  let η : Measure (EuclideanSpace ℝ (Fin n)) := (volume.restrict (Set.Icc (0 : ℝ) 1)).map φ
  have hpreE : φ ⁻¹' E = Set.Icc (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, φ, PiLp.smul_apply, smul_eq_mul, e₀,
      PiLp.single_apply]
    refine ⟨fun h ↦ by simpa using h.1, fun ht ↦ ⟨by simpa using ht, fun i hi ↦ ?_⟩⟩
    have hne : i ≠ ⟨0, hn⟩ := fun h ↦ hi (by simp [h])
    simp [hne]
  refine ⟨hE_closed, η, 2, by norm_num, ?_, fun x hx r hr ↦ ?_⟩
  · rw [Measure.map_apply hφ_cont.measurable hE_closed.measurableSet, hpreE,
      Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc, sub_zero]; simp
  · have hx_eq : x = x.ofLp ⟨0, hn⟩ • e₀ := by
      apply WithLp.ofLp_injective 2; funext i
      by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        subst hi0; simp [e₀]
      · have hne : i ≠ ⟨0, hn⟩ := fun h ↦ hi (by simp [h])
        simp [hx.2 i hi, e₀, hne]
    set t₀ := x.ofLp ⟨0, hn⟩
    have hpreB : φ ⁻¹' Metric.closedBall x r = Set.Icc (t₀ - r) (t₀ + r) := by
      ext t
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, hx_eq, show φ t = t • e₀ from rfl,
        ← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_sub_le_iff]
      simp only [Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    rw [Measure.map_apply hφ_cont.measurable measurableSet_closedBall, hpreB,
      Measure.restrict_apply measurableSet_Icc, Real.rpow_one]
    refine ⟨?_, ?_⟩
    · by_cases ht : t₀ ≤ 1 / 2
      · have hsub : Set.Icc t₀ (t₀ + r / 2) ⊆ Set.Icc (t₀ - r) (t₀ + r) ∩ Set.Icc 0 1 :=
          fun t ht' ↦ ⟨⟨by linarith [ht'.1, hr.1], by linarith [ht'.2, hr.1]⟩,
            ⟨hx.1.1.trans ht'.1, by linarith [ht'.2, hr.2]⟩⟩
        calc ENNReal.ofReal (2⁻¹ * r) = volume (Set.Icc t₀ (t₀ + r / 2)) := by
              rw [Real.volume_Icc, show t₀ + r / 2 - t₀ = 2⁻¹ * r by ring]
          _ ≤ volume (Set.Icc (t₀ - r) (t₀ + r) ∩ Set.Icc 0 1) := measure_mono hsub
      · push Not at ht
        have hsub : Set.Icc (t₀ - r / 2) t₀ ⊆ Set.Icc (t₀ - r) (t₀ + r) ∩ Set.Icc 0 1 :=
          fun t ht' ↦ ⟨⟨by linarith [ht'.1, hr.1], by linarith [ht'.2, hr.1]⟩,
            ⟨by linarith [ht'.1, hr.2], ht'.2.trans hx.1.2⟩⟩
        calc ENNReal.ofReal (2⁻¹ * r) = volume (Set.Icc (t₀ - r / 2) t₀) := by
              rw [Real.volume_Icc, show t₀ - (t₀ - r / 2) = 2⁻¹ * r by ring]
          _ ≤ volume (Set.Icc (t₀ - r) (t₀ + r) ∩ Set.Icc 0 1) := measure_mono hsub
    · calc volume (Set.Icc (t₀ - r) (t₀ + r) ∩ Set.Icc 0 1)
          ≤ volume (Set.Icc (t₀ - r) (t₀ + r)) := measure_mono inter_subset_left
        _ = ENNReal.ofReal (2 * r) := by
            rw [Real.volume_Icc, show t₀ + r - (t₀ - r) = 2 * r by ring]

end Witnesses

/-- **Lemma 4.2(1)** (`main.tex:1113-1119`): Upper bound
`μ(B(x, r)) ≤ μ * \phi_r^m(x)` for a Borel probability measure. -/
theorem measure_closedBall_le_radialConv {n m : ℕ} (_hm : 0 < m) (_hmn : m ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    μ.real (Metric.closedBall x r) ≤ radialConv μ m r x := by
  have hle : ∀ y, (Metric.closedBall x r).indicator (fun _ ↦ (1 : ℝ)) y ≤
      radialKernel m r (x - y) := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall x r
    · have hxy : ‖x - y‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
      simp [hy, radialKernel_eq_one_of_norm_le m hxy]
    · simp [hy, radialKernel_nonneg m hr.le (x - y)]
  calc μ.real (Metric.closedBall x r)
      = ∫ y, (Metric.closedBall x r).indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ radialConv μ m r x := by
        rw [radialConv_def]
        exact integral_mono ((integrable_const _).indicator measurableSet_closedBall)
          (integrable_radialKernel_sub μ m hr.le x) hle

end AhlforsRegularity

end Papers.arxiv_1806_04636

end
