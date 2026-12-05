module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Galvin, "An elementary proof of an
   isoperimetric inequality for paths with finite $p$-variation", arXiv:1801.00303v1,
   https://arxiv.org/abs/1801.00303. Original paper copyright (c) 2016-2018 George Galvin
   (August 2016 manuscript, submitted 2017-12-31), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1801_00303.YoungReduction

import PaperLib.Analysis.BoundedVariation.Polygonal.Contraction
import PaperLib.Analysis.BoundedVariation.Polygonal.PlanarArea
import PaperLib.Analysis.BoundedVariation.PVariation.Calculus

/-!
# Uniform Polygonal Winding Convergence and Isoperimetric $p$-Variation Inequality

Uniform-subdivision polygonal winding-number convergence off the trace and almost everywhere on
`EuclideanSpace ℝ (Fin 2)` (for `0 < p < 2`), Fatou passage to the $L^q$ limit giving
`Integrable` and `MemLp` regularity for `1 ≤ q < 2 / p`, the explicit isoperimetric $p$-variation
winding-number inequality in both planar Euclidean and iterated double-integral forms, and a
nontrivial unit-circle witness, formalized from George Galvin, *An elementary proof of an
isoperimetric inequality for paths with finite $p$-variation* (`arXiv:1801.00303v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1801_00303.eventually_planarWindingNumber_uniformStrictPartition_eq`,
  `Papers.arxiv_1801_00303.tendsto_planarWindingNumber_uniformStrictPartition`,
  `Papers.arxiv_1801_00303.tendsto_planarWindingNumber_uniformStrictPartition_of_notMem_union`,
  `Papers.arxiv_1801_00303.liminf_planarWindingNumber_uniformStrictPartition_eq`,
  `Papers.arxiv_1801_00303.liminf_planarWindingNumber_uniformStrictPartition_eq_of_notMem_union`,
  `Papers.arxiv_1801_00303.ae_tendsto_planarWindingNumber_uniformStrictPartition`: uniform
  polygonal winding-number convergence off the trace and almost everywhere for `0 < p < 2`.
- `Papers.arxiv_1801_00303.integrable_abs_planarWindingNumber_rpow`,
  `Papers.arxiv_1801_00303.memLp_planarWindingNumber`: $L^q$ integrability and `MemLp`
  regularity of `planarWindingNumber γ` for `0 < p < 2` and `1 ≤ q < 2 / p`.
- `Papers.arxiv_1801_00303.isoperimetric_winding_inequality_of_pos`,
  `Papers.arxiv_1801_00303.isoperimetric_winding_inequality`,
  `Papers.arxiv_1801_00303.isoperimetric_winding_double_integral_inequality_of_pos`,
  `Papers.arxiv_1801_00303.isoperimetric_winding_double_integral_inequality`: the explicit
  isoperimetric $p$-variation winding-number inequality in Euclidean and double-integral forms.
- `Papers.arxiv_1801_00303.exists_nontrivial_isoperimetric_winding_inequality`: concrete
  non-vacuity witness on the unit circle for `p = 1` and `q = 1`.

## Source correspondence

Corresponds to Section 3 (`Lemma 3.3`, Eq. (18), `GalvinWindingNumber.tex` lines 377–422) and
Section 1 (`Theorem 1.1`, `GalvinWindingNumber.tex` lines 63–70) of `arXiv:1801.00303v1`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1801_00303

/-! ### 1. Uniform polygonal winding-number convergence -/

/-- For a continuous closed planar path `γ` on `[0, 1]` avoiding `z`, the winding numbers of the
uniform polygonal interpolants `(uniformStrictPartition (n + 1) _).interp γ` around `z` are
eventually equal to `planarWindingNumber γ z`. -/
theorem eventually_planarWindingNumber_uniformStrictPartition_eq
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1))
    (hclosed : γ 0 = γ 1) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ γ '' Icc 0 1) :
    ∀ᶠ n : ℕ in atTop,
      planarWindingNumber ((uniformStrictPartition (n + 1) (Nat.succ_pos n)).interp γ) z =
        planarWindingNumber γ z := by
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hcont
  have hK_ne : (γ '' Icc 0 1).Nonempty := ⟨γ 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hK.exists_isMinOn hK_ne
    (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w - z‖).continuousOn
  have hr_pos : 0 < ‖w₀ - z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hz (heq ▸ hw₀_mem))
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_piecewiseLinear hcont
      (IntervalSubdivision.tendsto_mesh_uniform zero_le_one))
    ‖w₀ - z‖ hr_pos
  filter_upwards [hunif] with n hn
  let P := uniformStrictPartition (n + 1) (Nat.succ_pos n)
  have hP_closed : P.interp γ 0 = P.interp γ 1 := by
    simp [StrictPartition.interp_zero, StrictPartition.interp_right, hclosed]
  refine planarWindingNumber_eq_of_norm_sub_lt (P.continuousOn_interp γ) hcont hP_closed hclosed
    fun t ht ↦ ?_
  have hdist : ‖P.interp γ t - γ t‖ < ‖w₀ - z‖ := by
    rw [← dist_eq_norm, dist_comm, uniformStrictPartition_interp]
    exact hn t ht
  exact hdist.trans_le (hw₀_min ⟨t, ht, rfl⟩)

/-- For a continuous closed planar path `γ` on `[0, 1]` avoiding `z`, the winding numbers of the
uniform polygonal interpolants `(uniformStrictPartition (n + 1) _).interp γ` around `z` converge
to `planarWindingNumber γ z`. -/
theorem tendsto_planarWindingNumber_uniformStrictPartition
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1))
    (hclosed : γ 0 = γ 1) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ γ '' Icc 0 1) :
    Tendsto
      (fun n : ℕ ↦
        planarWindingNumber ((uniformStrictPartition (n + 1) (Nat.succ_pos n)).interp γ) z)
      atTop (𝓝 (planarWindingNumber γ z)) :=
  tendsto_const_nhds.congr'
    ((eventually_planarWindingNumber_uniformStrictPartition_eq hcont hclosed hz).mono
      fun _ h ↦ h.symm)

/-- Convergence of the uniform polygonal winding numbers at every point outside the union of
the curve trace and all uniform polygonal interpolant traces. -/
theorem tendsto_planarWindingNumber_uniformStrictPartition_of_notMem_union
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1))
    (hclosed : γ 0 = γ 1) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∉ (γ '' Icc 0 1) ∪
      ⋃ n : ℕ, (uniformStrictPartition (n + 1) (Nat.succ_pos n)).interp γ '' Icc 0 1) :
    Tendsto
      (fun n : ℕ ↦
        planarWindingNumber ((uniformStrictPartition (n + 1) (Nat.succ_pos n)).interp γ) z)
      atTop (𝓝 (planarWindingNumber γ z)) :=
  tendsto_planarWindingNumber_uniformStrictPartition hcont hclosed fun h ↦ hz (Or.inl h)

/-- For a continuous closed planar path `γ` on `[0, 1]` avoiding `z`, the `liminf` of the uniform
polygonal winding numbers around `z` equals `planarWindingNumber γ z`. -/
theorem liminf_planarWindingNumber_uniformStrictPartition_eq
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1))
    (hclosed : γ 0 = γ 1) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ γ '' Icc 0 1) :
    liminf
        (fun n : ℕ ↦
          planarWindingNumber ((uniformStrictPartition (n + 1) (Nat.succ_pos n)).interp γ) z)
        atTop =
      planarWindingNumber γ z := by
  rw [liminf_congr (eventually_planarWindingNumber_uniformStrictPartition_eq hcont hclosed hz),
    liminf_const]

/-- For a continuous closed planar path `γ` on `[0, 1]`, at every point outside the union of the
curve trace and all uniform polygonal interpolant traces, the `liminf` of the uniform polygonal
winding numbers equals `planarWindingNumber γ z`. -/
theorem liminf_planarWindingNumber_uniformStrictPartition_eq_of_notMem_union
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1))
    (hclosed : γ 0 = γ 1) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∉ (γ '' Icc 0 1) ∪
      ⋃ n : ℕ, (uniformStrictPartition (n + 1) (Nat.succ_pos n)).interp γ '' Icc 0 1) :
    liminf
        (fun n : ℕ ↦
          planarWindingNumber ((uniformStrictPartition (n + 1) (Nat.succ_pos n)).interp γ) z)
        atTop =
      planarWindingNumber γ z :=
  liminf_planarWindingNumber_uniformStrictPartition_eq hcont hclosed fun h ↦ hz (Or.inl h)

/-- For a continuous closed planar path `γ` on `[0, 1]` of finite $p$-variation with `0 < p < 2`,
the uniform polygonal winding numbers converge to `planarWindingNumber γ z` Lebesgue-almost
everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem ae_tendsto_planarWindingNumber_uniformStrictPartition {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1))
    (hclosed : γ 0 = γ 1) (hvar : HasFinitePVariationOn p γ (Icc 0 1)) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin 2) ∂volume,
      Tendsto
        (fun n : ℕ ↦
          planarWindingNumber ((uniformStrictPartition (n + 1) (Nat.succ_pos n)).interp γ) z)
        atTop (𝓝 (planarWindingNumber γ z)) := by
  have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin 2) ∂volume, z ∉ γ '' Icc 0 1 :=
    ae_iff.mpr (by
      simpa only [not_not, ofPred_mem_eq] using
        measure_image_Icc_eq_zero_of_hasFinitePVariationOn_euclidean hp hp2 hcont hvar)
  filter_upwards [hae] with z hz
  exact tendsto_planarWindingNumber_uniformStrictPartition hcont hclosed hz

/-! ### 2. $L^q$ integrability and the isoperimetric $p$-variation winding inequality -/

private lemma lintegral_abs_planarWindingNumber_rpow_le {p q : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hq2 : q < 2 / p) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hvar : HasFinitePVariationOn p γ (Icc 0 1)) :
    (∫⁻ z : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (|planarWindingNumber γ z| ^ q)) ≤
      ENNReal.ofReal
        (((1 / 2 : ℝ) ^ (1 / q) * ((riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1) *
          pVariationSeminorm p γ (Icc 0 1) ^ (2 / q)) ^ q) := by
  let P : ℕ → StrictPartition 1 := fun n ↦ uniformStrictPartition (n + 1) (Nat.succ_pos n)
  let F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun n z ↦
    ENNReal.ofReal (|planarWindingNumber ((P n).interp γ) z| ^ q)
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦ by
    have hP_closed : (P n).interp γ 0 = (P n).interp γ 1 := by
      simp [StrictPartition.interp_zero, StrictPartition.interp_right, hclosed]
    have hm := measurable_planarWindingNumber ((P n).continuousOn_interp γ) hP_closed
    exact ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hm).pow_const q)
  have hae_tend := ae_tendsto_planarWindingNumber_uniformStrictPartition hp hp2 hcont hclosed hvar
  have hq0 : 0 ≤ q := zero_le_one.trans hq1
  have hcont_phi : Continuous fun r : ℝ ↦ ENNReal.ofReal (|r| ^ q) :=
    ENNReal.continuous_ofReal.comp (continuous_abs.rpow_const fun _ ↦ Or.inr hq0)
  have hae_liminf : ∀ᵐ z : EuclideanSpace ℝ (Fin 2) ∂volume,
      ENNReal.ofReal (|planarWindingNumber γ z| ^ q) = liminf (fun n ↦ F n z) atTop := by
    filter_upwards [hae_tend] with z hz
    exact (Tendsto.liminf_eq (hcont_phi.continuousAt.tendsto.comp hz)).symm
  have hfatou :
      (∫⁻ z : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (|planarWindingNumber γ z| ^ q)) ≤
        liminf (fun n ↦ ∫⁻ z : EuclideanSpace ℝ (Fin 2), F n z) atTop := by
    rw [lintegral_congr_ae hae_liminf]
    exact MeasureTheory.lintegral_liminf_le hF_meas
  have hbound : ∀ n : ℕ,
      (∫⁻ z : EuclideanSpace ℝ (Fin 2), F n z) ≤
        ENNReal.ofReal
          (((1 / 2 : ℝ) ^ (1 / q) * ((riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1) *
            pVariationSeminorm p γ (Icc 0 1) ^ (2 / q)) ^ q) := fun n ↦
    lintegral_abs_planarWindingNumber_interp_rpow_le hp hq1 hq2 hclosed hvar (P n)
  exact hfatou.trans (liminf_le_of_frequently_le (Eventually.of_forall hbound).frequently)

/-- Lebesgue integrability of `z ↦ |planarWindingNumber γ z| ^ q` on `EuclideanSpace ℝ (Fin 2)`
for a continuous closed curve `γ` on `[0, 1]` of finite $p$-variation (`0 < p < 2`,
`1 ≤ q < 2 / p`). -/
theorem integrable_abs_planarWindingNumber_rpow {p q : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hq2 : q < 2 / p) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hvar : HasFinitePVariationOn p γ (Icc 0 1)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ |planarWindingNumber γ z| ^ q) volume := by
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ |planarWindingNumber γ z| ^ q) :=
    (continuous_abs.measurable.comp (measurable_planarWindingNumber hcont hclosed)).pow_const q
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hlin : (∫⁻ z : EuclideanSpace ℝ (Fin 2), ‖|planarWindingNumber γ z| ^ q‖ₑ) =
      ∫⁻ z : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (|planarWindingNumber γ z| ^ q) :=
    lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)])
  rw [HasFiniteIntegral, hlin]
  exact (lintegral_abs_planarWindingNumber_rpow_le hp hp2 hq1 hq2 hcont hclosed hvar).trans_lt
    ENNReal.ofReal_lt_top

/-- Membership of `planarWindingNumber γ` in `L^q(EuclideanSpace ℝ (Fin 2))` for a continuous
closed curve `γ` on `[0, 1]` of finite $p$-variation (`0 < p < 2`, `1 ≤ q < 2 / p`). -/
theorem memLp_planarWindingNumber {p q : ℝ} (hp : 0 < p) (hp2 : p < 2) (hq1 : 1 ≤ q)
    (hq2 : q < 2 / p) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1))
    (hclosed : γ 0 = γ 1) (hvar : HasFinitePVariationOn p γ (Icc 0 1)) :
    MemLp (planarWindingNumber γ) (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  refine (integrable_norm_rpow_iff
    (measurable_planarWindingNumber hcont hclosed).aestronglyMeasurable
    hp0 ENNReal.ofReal_ne_top).mp ?_
  simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using
    integrable_abs_planarWindingNumber_rpow hp hp2 hq1 hq2 hcont hclosed hvar

/-- **Isoperimetric $p$-variation winding inequality (`0 < p < 2`).** For a continuous closed
curve `γ` on `[0, 1]` of finite $p$-variation (`0 < p < 2`) and `1 ≤ q < 2 / p`, the $L^q$ norm of
`planarWindingNumber γ` is bounded by `(1 / 2) ^ (1 / q) * ((riemannZeta (2 / (p * q))).re - 1) *
pVariationSeminorm p γ (Icc 0 1) ^ (2 / q)`. -/
theorem isoperimetric_winding_inequality_of_pos {p q : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hq2 : q < 2 / p) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hvar : HasFinitePVariationOn p γ (Icc 0 1)) :
    (∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber γ z| ^ q) ^ (1 / q) ≤
      (1 / 2 : ℝ) ^ (1 / q) * ((riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1) *
        pVariationSeminorm p γ (Icc 0 1) ^ (2 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hpq_pos : 0 < p * q := mul_pos hp hq0
  have hpq_lt : p * q < 2 := (lt_div_iff₀' hp).mp hq2
  have hs : 1 < 2 / (p * q) := (one_lt_div hpq_pos).mpr hpq_lt
  have hzeta_pos : 0 < (riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1 :=
    sub_pos.mpr (one_lt_riemannZeta_re hs)
  let M : ℝ :=
    (1 / 2 : ℝ) ^ (1 / q) * ((riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1) *
      pVariationSeminorm p γ (Icc 0 1) ^ (2 / q)
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (mul_nonneg (by positivity) hzeta_pos.le)
      (Real.rpow_nonneg (pVariationSeminorm_nonneg p γ (Icc 0 1)) _)
  have hint := integrable_abs_planarWindingNumber_rpow hp hp2 hq1 hq2 hcont hclosed hvar
  have hlin := lintegral_abs_planarWindingNumber_rpow_le hp hp2 hq1 hq2 hcont hclosed hvar
  have heq : (∫⁻ z : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (|planarWindingNumber γ z| ^ q)) =
      ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber γ z| ^ q) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg _) q)).symm
  rw [heq, ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM_nonneg q)] at hlin
  have hint_nonneg : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber γ z| ^ q :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg _) q
  have hpow := Real.rpow_le_rpow hint_nonneg hlin (one_div_nonneg.mpr hq0.le)
  rwa [← Real.rpow_mul hM_nonneg, mul_one_div_cancel hq0.ne', Real.rpow_one] at hpow

/-- **Isoperimetric $p$-variation winding inequality (`1 ≤ p < 2`).** For a continuous closed
curve `γ` on `[0, 1]` of finite $p$-variation (`1 ≤ p < 2`) and `1 ≤ q < 2 / p`, the $L^q$ norm of
`planarWindingNumber γ` is bounded by `(1 / 2) ^ (1 / q) * ((riemannZeta (2 / (p * q))).re - 1) *
pVariationSeminorm p γ (Icc 0 1) ^ (2 / q)`. -/
theorem isoperimetric_winding_inequality {p q : ℝ} (hp : 1 ≤ p) (hp2 : p < 2) (hq1 : 1 ≤ q)
    (hq2 : q < 2 / p) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1))
    (hclosed : γ 0 = γ 1) (hvar : HasFinitePVariationOn p γ (Icc 0 1)) :
    (∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber γ z| ^ q) ^ (1 / q) ≤
      (1 / 2 : ℝ) ^ (1 / q) * ((riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1) *
        pVariationSeminorm p γ (Icc 0 1) ^ (2 / q) :=
  isoperimetric_winding_inequality_of_pos (zero_lt_one.trans_le hp) hp2 hq1 hq2 hcont hclosed hvar

/-- **Iterated double-integral isoperimetric winding inequality (`0 < p < 2`).** Coordinate
double-integral version of `isoperimetric_winding_inequality_of_pos` over
`(x, y) ↦ planeVec x y`. -/
theorem isoperimetric_winding_double_integral_inequality_of_pos {p q : ℝ} (hp : 0 < p)
    (hp2 : p < 2) (hq1 : 1 ≤ q) (hq2 : q < 2 / p) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hvar : HasFinitePVariationOn p γ (Icc 0 1)) :
    (∫ x : ℝ, ∫ y : ℝ, |planarWindingNumber γ (planeVec x y)| ^ q) ^ (1 / q) ≤
      (1 / 2 : ℝ) ^ (1 / q) * ((riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1) *
        pVariationSeminorm p γ (Icc 0 1) ^ (2 / q) := by
  rw [← integral_plane_eq_double_integral
    (integrable_abs_planarWindingNumber_rpow hp hp2 hq1 hq2 hcont hclosed hvar)]
  exact isoperimetric_winding_inequality_of_pos hp hp2 hq1 hq2 hcont hclosed hvar

/-- **Iterated double-integral isoperimetric winding inequality (`1 ≤ p < 2`).** Coordinate
double-integral version of `isoperimetric_winding_inequality` over `(x, y) ↦ planeVec x y`. -/
theorem isoperimetric_winding_double_integral_inequality {p q : ℝ} (hp : 1 ≤ p) (hp2 : p < 2)
    (hq1 : 1 ≤ q) (hq2 : q < 2 / p) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hvar : HasFinitePVariationOn p γ (Icc 0 1)) :
    (∫ x : ℝ, ∫ y : ℝ, |planarWindingNumber γ (planeVec x y)| ^ q) ^ (1 / q) ≤
      (1 / 2 : ℝ) ^ (1 / q) * ((riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1) *
        pVariationSeminorm p γ (Icc 0 1) ^ (2 / q) :=
  isoperimetric_winding_double_integral_inequality_of_pos (zero_lt_one.trans_le hp) hp2 hq1 hq2
    hcont hclosed hvar

/-! ### 3. Concrete non-vacuity witness -/

private noncomputable def unitCircleLoop (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t))

private lemma norm_unitCircleLoop (t : ℝ) : ‖unitCircleLoop t‖ = 1 := by
  rw [unitCircleLoop, norm_planeVec, Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma lipschitzWith_unitCircleLoop :
    LipschitzWith (⟨4 * Real.pi, by positivity⟩ : ℝ≥0) unitCircleLoop := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  have hcos : |Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * t)| ≤
      2 * Real.pi * |s - t| := by
    have h1 := Real.lipschitzWith_cos.dist_le_mul (2 * Real.pi * s) (2 * Real.pi * t)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos Real.two_pi_pos] at h1
    exact h1
  have hsin : |Real.sin (2 * Real.pi * s) - Real.sin (2 * Real.pi * t)| ≤
      2 * Real.pi * |s - t| := by
    have h1 := Real.lipschitzWith_sin.dist_le_mul (2 * Real.pi * s) (2 * Real.pi * t)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos Real.two_pi_pos] at h1
    exact h1
  rw [dist_eq_norm, Real.dist_eq]
  dsimp only [unitCircleLoop]
  rw [planeVec_sub, norm_planeVec]
  change √((Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * t)) ^ 2 +
      (Real.sin (2 * Real.pi * s) - Real.sin (2 * Real.pi * t)) ^ 2) ≤ 4 * Real.pi * |s - t|
  have hsq1 : (Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * t)) ^ 2 ≤
      (2 * Real.pi * |s - t|) ^ 2 := by
    rw [← sq_abs (Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * t))]
    exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
  have hsq2 : (Real.sin (2 * Real.pi * s) - Real.sin (2 * Real.pi * t)) ^ 2 ≤
      (2 * Real.pi * |s - t|) ^ 2 := by
    rw [← sq_abs (Real.sin (2 * Real.pi * s) - Real.sin (2 * Real.pi * t))]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hsq :
      (Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * t)) ^ 2 +
          (Real.sin (2 * Real.pi * s) - Real.sin (2 * Real.pi * t)) ^ 2 ≤
        (4 * Real.pi * |s - t|) ^ 2 :=
    calc (Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * t)) ^ 2 +
          (Real.sin (2 * Real.pi * s) - Real.sin (2 * Real.pi * t)) ^ 2
        ≤ (2 * Real.pi * |s - t|) ^ 2 + (2 * Real.pi * |s - t|) ^ 2 := add_le_add hsq1 hsq2
      _ ≤ (4 * Real.pi * |s - t|) ^ 2 := by linarith [sq_nonneg (Real.pi * |s - t|)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma planarWindingNumber_unitCircleLoop_of_mem_ball {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :
    planarWindingNumber unitCircleLoop z = 1 := by
  have hcont : ContinuousOn unitCircleLoop (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact continuous_planeVec_uncurry.comp
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).prodMk
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hclosed : unitCircleLoop 0 = unitCircleLoop 1 := by simp [unitCircleLoop]
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ unitCircleLoop '' Icc 0 1 := by
    rintro ⟨t, _, ht⟩
    have hnorm := norm_unitCircleLoop t
    rw [ht, norm_zero] at hnorm
    norm_num at hnorm
  have hθ : IsAngleLift unitCircleLoop 0 (fun t ↦ 2 * Real.pi * t) := by
    refine isAngleLift_iff.mpr ⟨(continuous_const.mul continuous_id).continuousOn, fun t _ ↦ ?_⟩
    rw [unitDirection_def, sub_zero, norm_unitCircleLoop, inv_one, one_smul, unitCircleLoop]
  have hw0 : planarWindingNumber unitCircleLoop 0 = 1 := by
    rw [planarWindingNumber_eq_of_isAngleLift hcont h0_notMem hθ]
    simp [Real.two_pi_pos.ne']
  have htrans : planarWindingNumber unitCircleLoop z =
      planarWindingNumber (fun t ↦ unitCircleLoop t - z) 0 := by
    rw [planarWindingNumber_sub_const, zero_add]
  have hnorm_z : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [htrans, ← hw0]
  refine planarWindingNumber_eq_of_norm_sub_lt (hcont.sub continuousOn_const) hcont
    (by simp [hclosed]) hclosed fun t _ ↦ ?_
  calc ‖unitCircleLoop t - z - unitCircleLoop t‖
      = ‖z‖ := by rw [sub_sub_cancel_left, norm_neg]
    _ < 1 := hnorm_z.trans (by norm_num)
    _ = ‖unitCircleLoop t - 0‖ := by rw [sub_zero, norm_unitCircleLoop]

/-- Concrete non-vacuity witness for the isoperimetric winding inequality: for `p = 1`, `q = 1`,
and the unit circle loop `t ↦ (cos (2πt), sin (2πt))`, all hypotheses hold, the $L^1$ norm of the
winding number is strictly positive, and the upper bound is satisfied. -/
theorem exists_nontrivial_isoperimetric_winding_inequality :
    ∃ (p q : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      1 ≤ p ∧ p < 2 ∧ 1 ≤ q ∧ q < 2 / p ∧
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧
      HasFinitePVariationOn p γ (Icc 0 1) ∧
      0 < (∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber γ z| ^ q) ^ (1 / q) ∧
      (∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber γ z| ^ q) ^ (1 / q) ≤
        (1 / 2 : ℝ) ^ (1 / q) * ((riemannZeta ((2 / (p * q) : ℝ) : ℂ)).re - 1) *
          pVariationSeminorm p γ (Icc 0 1) ^ (2 / q) := by
  have hcont : ContinuousOn unitCircleLoop (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact continuous_planeVec_uncurry.comp
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).prodMk
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hclosed : unitCircleLoop 0 = unitCircleLoop 1 := by simp [unitCircleLoop]
  have hid : HasFinitePVariationOn (1 : ℝ) (id : ℝ → ℝ) (Icc 0 1) := by
    rw [hasFinitePVariationOn_iff, ePVariationOn_id_Icc le_rfl zero_le_one]
    norm_num
  have hvar : HasFinitePVariationOn (1 : ℝ) unitCircleLoop (Icc 0 1) :=
    lipschitzWith_unitCircleLoop.hasFinitePVariationOn_comp zero_le_one hid
  have hint_ind :
      Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) volume :=
    (integrableOn_const
      (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1 / 2)).ne
      ).integrable_indicator measurableSet_ball
  have hint_γ :
      Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
        |planarWindingNumber unitCircleLoop z| ^ (1 : ℝ)) volume :=
    integrable_abs_planarWindingNumber_rpow zero_lt_one (by norm_num) le_rfl (by norm_num)
      hcont hclosed hvar
  have hle :
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤
      fun z : EuclideanSpace ℝ (Fin 2) ↦ |planarWindingNumber unitCircleLoop z| ^ (1 : ℝ) := by
    intro z
    dsimp only
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
    · rw [Set.indicator_of_mem hz, Pi.one_apply,
        planarWindingNumber_unitCircleLoop_of_mem_ball hz]
      norm_num
    · rw [Set.indicator_of_notMem hz]
      exact Real.rpow_nonneg (abs_nonneg _) 1
  have hball_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      measure_ball_lt_top.ne
  have hint_pos :
      0 < (∫ z : EuclideanSpace ℝ (Fin 2),
        |planarWindingNumber unitCircleLoop z| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) := by
    rw [div_one, Real.rpow_one]
    calc 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := hball_pos
      _ = ∫ z : EuclideanSpace ℝ (Fin 2),
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)).indicator
              (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z :=
          (integral_indicator_one measurableSet_ball).symm
      _ ≤ ∫ z : EuclideanSpace ℝ (Fin 2), |planarWindingNumber unitCircleLoop z| ^ (1 : ℝ) :=
          integral_mono hint_ind hint_γ hle
  exact ⟨1, 1, unitCircleLoop, le_rfl, by norm_num, le_rfl, by norm_num, hcont, hclosed, hvar,
    hint_pos, isoperimetric_winding_inequality le_rfl (by norm_num) le_rfl (by norm_num)
      hcont hclosed hvar⟩

end Papers.arxiv_1801_00303

end
