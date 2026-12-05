module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Improved results on the
   oscillation of the modulus of the Rudin-Shapiro polynomials on the unit circle",
   arXiv:1802.02906, https://arxiv.org/abs/1802.02906, DOI: https://doi.org/10.1090/proc/14490.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Polynomial.RudinShapiro.MontgomeryDistribution
public import Papers.arxiv_1802_02906.DyadicNodes

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Montgomery's Conjecture and Jordan-Measurability Sharpness

This module formalizes Montgomery's conjecture on the unit-disk value equidistribution of the
normalized Rudin–Shapiro polynomials $P_k(e^{it}) / \sqrt{2^{k+1}}$ and
$Q_k(e^{it}) / \sqrt{2^{k+1}}$, concrete Jordan-measurable domain witnesses, and the Borel
null-set sharpness counterexample from Section 1 (`main.tex`, lines 139–153, Conjecture 1.2) of
Tamás Erdélyi, *Improved results on the oscillation of the modulus of the Rudin-Shapiro polynomials
on the unit circle* (`arXiv:1802.02906`), proved from standard Lean axioms:

1. **Montgomery's unit-disk equidistribution (`main.tex`, lines 141–152)**:
   For every Jordan-measurable subset $E \subseteq D = \{z \in \mathbb{C} : |z| < 1\}$
   (`MeasureTheory.volume (frontier E) = 0`), the one-dimensional Lebesgue measures on both
   $K = \mathbb{R} / 2\pi\mathbb{Z}$ (`AddCircle (2 * Real.pi)`) and $[0, 2\pi)$ where the
   normalized evaluations land in $E$ converge to $2\,\mathrm{vol}(E)$ in `.toReal` and `ENNReal`
   forms (`conjecture_1_2_addCircle_P`, `conjecture_1_2_addCircle_Q`,
   `conjecture_1_2_addCircle_P_ennreal`, `conjecture_1_2_addCircle_Q_ennreal`,
   `conjecture_1_2_Ico_P`, `conjecture_1_2_Ico_Q`, `conjecture_1_2_Ico_P_ennreal`,
   `conjecture_1_2_Ico_Q_ennreal`, `conjecture_1_2_repaired`).
2. **Concrete Jordan-measurable domain witnesses and radial recovery (`main.tex`, line 139)**:
   Open concentric disks (`conjecture_1_2_ball_witness`), open annuli
   (`conjecture_1_2_annulus_witness`) together with recovery of open-interval squared-modulus
   equidistribution for `rsModSqPCircle` (`conjecture_1_2_annulus_rsModSqPCircle`), and open
   axis-aligned squares (`conjecture_1_2_rect_witness`).
3. **Source erratum — Borel null-set sharpness (`main.tex`, line 149)**:
   Line 149 states Conjecture 1.2 for *"any measurable set $E \subset D$"* without requiring
   $\mathrm{vol}(\partial E) = 0$. The literal Borel-measurable claim fails: the intersection of
   $D$ with the countable union of the smooth unit-circle curves of $P_k / \sqrt{2^{k+1}}$ and
   $Q_k / \sqrt{2^{k+1}}$ is a Borel set of planar measure $0$ whose preimage on $K$ and in
   $[0, 2\pi)$ has full measure $2\pi$ for every $k \in \mathbb{N}$
   (`erratum_conjecture_1_2_counterexample_addCircle`, `not_conjecture_1_2_literal_addCircle`,
   `not_conjecture_1_2_literal_Ico`).
-/

public section

open scoped Polynomial Real ENNReal

namespace Papers.arxiv_1802_02906

local instance instFactTwoPiPosMontgomeryConjecture : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Montgomery's Unit-Disk Equidistribution -/

section MontgomeryEquidistribution

/-- Montgomery's unit-disk equidistribution on `AddCircle (2 * Real.pi)` for $P_k$ (`.toReal`
form): for every Jordan-measurable subset $E \subseteq D$ (`volume (frontier E) = 0`),
$m(\{x \in K : P_k(e^{ix}) / \sqrt{2^{k+1}} \in E\}) \to 2 m_2(E)$ as $k \to \infty$. -/
theorem conjecture_1_2_addCircle_P {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) :=
  Polynomial.tendsto_volume_addCircle_rudinShapiroP_mem hEsub hEbd

/-- Montgomery's unit-disk equidistribution on `AddCircle (2 * Real.pi)` for $Q_k$ (`.toReal`
form). -/
theorem conjecture_1_2_addCircle_Q {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (Polynomial.rudinShapiroQ k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) :=
  Polynomial.tendsto_volume_addCircle_rudinShapiroQ_mem hEsub hEbd

/-- Montgomery's unit-disk equidistribution on `AddCircle (2 * Real.pi)` for $P_k$ (`ENNReal`
measure form). -/
theorem conjecture_1_2_addCircle_P_ennreal {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E})
      Filter.atTop (nhds (ENNReal.ofReal (2 * (MeasureTheory.volume E).toReal))) :=
  Polynomial.tendsto_volume_addCircle_rudinShapiroP_mem_ennreal hEsub hEbd

/-- Montgomery's unit-disk equidistribution on `AddCircle (2 * Real.pi)` for $Q_k$ (`ENNReal`
measure form). -/
theorem conjecture_1_2_addCircle_Q_ennreal {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (Polynomial.rudinShapiroQ k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E})
      Filter.atTop (nhds (ENNReal.ofReal (2 * (MeasureTheory.volume E).toReal))) :=
  Polynomial.tendsto_volume_addCircle_rudinShapiroQ_mem_ennreal hEsub hEbd

/-- Montgomery's unit-disk equidistribution on `[0, 2π)` for $P_k$ (`.toReal` form). -/
theorem conjecture_1_2_Ico_P {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        Polynomial.rudinShapiroNormP k t ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) :=
  Polynomial.tendsto_volume_rudinShapiroNormP_mem hEsub hEbd

/-- Montgomery's unit-disk equidistribution on `[0, 2π)` for $Q_k$ (`.toReal` form). -/
theorem conjecture_1_2_Ico_Q {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        Polynomial.rudinShapiroNormQ k t ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) :=
  Polynomial.tendsto_volume_rudinShapiroNormQ_mem hEsub hEbd

/-- Montgomery's unit-disk equidistribution on `[0, 2π)` for $P_k$ (`ENNReal` measure form). -/
theorem conjecture_1_2_Ico_P_ennreal {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        Polynomial.rudinShapiroNormP k t ∈ E})
      Filter.atTop (nhds (ENNReal.ofReal (2 * (MeasureTheory.volume E).toReal))) :=
  Polynomial.tendsto_volume_rudinShapiroNormP_mem_ennreal hEsub hEbd

/-- Montgomery's unit-disk equidistribution on `[0, 2π)` for $Q_k$ (`ENNReal` measure form). -/
theorem conjecture_1_2_Ico_Q_ennreal {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        Polynomial.rudinShapiroNormQ k t ∈ E})
      Filter.atTop (nhds (ENNReal.ofReal (2 * (MeasureTheory.volume E).toReal))) :=
  Polynomial.tendsto_volume_rudinShapiroNormQ_mem_ennreal hEsub hEbd

/-- Combined Jordan-measurable resolution of Montgomery's conjecture (`volume (frontier E) = 0`),
on both `AddCircle (2 * Real.pi)` and `[0, 2π)` for $P_k$ and $Q_k$. -/
theorem conjecture_1_2_repaired {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) ∧
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (Polynomial.rudinShapiroQ k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) ∧
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        Polynomial.rudinShapiroNormP k t ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) ∧
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        Polynomial.rudinShapiroNormQ k t ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) :=
  ⟨conjecture_1_2_addCircle_P hEsub hEbd, conjecture_1_2_addCircle_Q hEsub hEbd,
    conjecture_1_2_Ico_P hEsub hEbd, conjecture_1_2_Ico_Q hEsub hEbd⟩

end MontgomeryEquidistribution

/-! ### Concrete Jordan-Measurable Domain Witnesses -/

section DomainWitnesses

/-- Open-disk witness for Montgomery's equidistribution: for any $0 < r \le 1$, the open disk
`Metric.ball (0 : ℂ) r` is a Jordan-measurable subset of the open unit disk with limit
$2\pi r^2$. -/
theorem conjecture_1_2_ball_witness {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈
          Metric.ball (0 : ℂ) r}).toReal)
      Filter.atTop (nhds (2 * Real.pi * r ^ 2)) := by
  have hsub : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1
  have hbd : MeasureTheory.volume (frontier (Metric.ball (0 : ℂ) r)) = 0 := by
    rw [frontier_ball (0 : ℂ) hr0.ne']
    exact MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume (0 : ℂ) r
  have hvol : 2 * (MeasureTheory.volume (Metric.ball (0 : ℂ) r)).toReal = 2 * Real.pi * r ^ 2 := by
    rw [Complex.volume_ball, ENNReal.toReal_mul, ← ENNReal.ofReal_pow hr0.le,
      ENNReal.toReal_ofReal (sq_nonneg r)]
    simp; ring
  simpa only [hvol] using conjecture_1_2_addCircle_P hsub hbd

/-- Open-annulus witness for Montgomery's equidistribution: for $0 < r_1 < r_2 \le 1$, the open
annulus `Metric.ball (0 : ℂ) r₂ \ Metric.closedBall (0 : ℂ) r₁` is a Jordan-measurable subset of
the open unit disk with limit $2\pi (r_2^2 - r_1^2)$. -/
theorem conjecture_1_2_annulus_witness {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (hr₂ : r₂ ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈
          Metric.ball (0 : ℂ) r₂ \ Metric.closedBall (0 : ℂ) r₁}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (r₂ ^ 2 - r₁ ^ 2))) := by
  let E : Set ℂ := Metric.ball (0 : ℂ) r₂ \ Metric.closedBall (0 : ℂ) r₁
  have hsub : E ⊆ Metric.ball (0 : ℂ) 1 := Set.sdiff_subset.trans (Metric.ball_subset_ball hr₂)
  have hfr_sub : frontier E ⊆ Metric.sphere (0 : ℂ) r₂ ∪ Metric.sphere (0 : ℂ) r₁ := by
    have hfr_diff : frontier E ⊆
        frontier (Metric.ball (0 : ℂ) r₂) ∪ frontier (Metric.closedBall (0 : ℂ) r₁) := by
      rw [show E = Metric.ball (0 : ℂ) r₂ ∩ (Metric.closedBall (0 : ℂ) r₁)ᶜ from rfl]
      refine (frontier_inter_subset _ _).trans (Set.union_subset_union
        Set.inter_subset_left (by rw [frontier_compl]; exact Set.inter_subset_right))
    refine hfr_diff.trans (Set.union_subset_union ?_ ?_)
    · rw [frontier_ball (0 : ℂ) (hr₁.trans h12).ne']
    · rw [frontier_closedBall (0 : ℂ) hr₁.ne']
  have hbd : MeasureTheory.volume (frontier E) = 0 :=
    MeasureTheory.measure_mono_null hfr_sub (MeasureTheory.measure_union_null
      (MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume (0 : ℂ) r₂)
      (MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume (0 : ℂ) r₁))
  have hvol : 2 * (MeasureTheory.volume E).toReal = 2 * Real.pi * (r₂ ^ 2 - r₁ ^ 2) := by
    have hcb_sub : Metric.closedBall (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) r₂ :=
      Metric.closedBall_subset_ball h12
    have hcb_fin : MeasureTheory.volume (Metric.closedBall (0 : ℂ) r₁) ≠ ⊤ := by
      rw [Complex.volume_closedBall]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    have hb_fin : MeasureTheory.volume (Metric.ball (0 : ℂ) r₂) ≠ ⊤ := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    have hdiff : MeasureTheory.volume E =
        MeasureTheory.volume (Metric.ball (0 : ℂ) r₂) -
          MeasureTheory.volume (Metric.closedBall (0 : ℂ) r₁) :=
      MeasureTheory.measure_sdiff hcb_sub measurableSet_closedBall.nullMeasurableSet hcb_fin
    rw [hdiff, ENNReal.toReal_sub_of_le (MeasureTheory.measure_mono hcb_sub) hb_fin,
      Complex.volume_ball, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← ENNReal.ofReal_pow (hr₁.trans h12).le, ← ENNReal.ofReal_pow hr₁.le,
      ENNReal.toReal_ofReal (sq_nonneg r₂), ENNReal.toReal_ofReal (sq_nonneg r₁)]
    simp; ring
  simpa only [E, hvol] using conjecture_1_2_addCircle_P hsub hbd

/-- Specializing Montgomery's open-annulus equidistribution to radii $\sqrt{\alpha} < \sqrt{\beta}$
($0 < \alpha < \beta \le 1$) recovers open-interval squared-modulus equidistribution for
`rsModSqPCircle` on `AddCircle (2 * Real.pi)` with limit $2\pi(\beta - \alpha)$. -/
theorem conjecture_1_2_annulus_rsModSqPCircle {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) ∈ Set.Ioo α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) := by
  have hβ_nn : 0 ≤ β := (hα.trans hαβ).le
  have hann := conjecture_1_2_annulus_witness (Real.sqrt_pos.mpr hα)
    (Real.sqrt_lt_sqrt hα.le hαβ) (Real.sqrt_le_one.mpr hβ)
  rw [Real.sq_sqrt hβ_nn, Real.sq_sqrt hα.le] at hann
  refine hann.congr fun k ↦ ?_
  congr 2; ext x
  have hsq : rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) =
      ‖(Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 :=
    QuotientAddGroup.induction_on x fun t ↦ by
      rw [rsModSqPCircle_coe, Polynomial.toAddCircle_coe_eq_eval_exp, rsModSqP_def, norm_div,
        Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by positivity)]
  change (Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈
      Metric.ball 0 √β \ Metric.closedBall 0 √α ↔
    rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) ∈ Set.Ioo α β
  rw [hsq, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
    not_le, Set.mem_Ioo]
  refine ⟨fun ⟨h2, h1⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · calc α = √α ^ 2 := (Real.sq_sqrt hα.le).symm
      _ < _ := (sq_lt_sq₀ (Real.sqrt_nonneg α) (norm_nonneg _)).mpr h1
  · calc _ < √β ^ 2 := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg β)).mpr h2
      _ = β := Real.sq_sqrt hβ_nn
  · exact (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg β)).mp (by rwa [Real.sq_sqrt hβ_nn])
  · exact (sq_lt_sq₀ (Real.sqrt_nonneg α) (norm_nonneg _)).mp (by rwa [Real.sq_sqrt hα.le])

/-- Open-rectangle witness for Montgomery's equidistribution: the open square
$\{z \in \mathbb{C} : \mathrm{Re}(z) \in (-1/2, 1/2),\ \mathrm{Im}(z) \in (-1/2, 1/2)\}$ lies
inside the open unit disk, has Jordan-measurable boundary, and yields limit $2$. -/
theorem conjecture_1_2_rect_witness :
    let R : Set ℂ :=
      Complex.equivRealProdCLM ⁻¹' (Set.Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ R}).toReal)
      Filter.atTop (nhds 2) := by
  intro R
  let S : Set (ℝ × ℝ) := Set.Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hsub : R ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rcases hz with ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩
    change -1 / 2 < z.re at hre1; change z.re < 1 / 2 at hre2
    change -1 / 2 < z.im at him1; change z.im < 1 / 2 at him2
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖z‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg z]
  have hfr_eq : frontier R = Complex.equivRealProdCLM ⁻¹' frontier S :=
    Complex.equivRealProdCLM.toHomeomorph.preimage_frontier S |>.symm
  have hfrS_vol : MeasureTheory.volume (frontier S) = 0 := by
    have hfrI : MeasureTheory.volume (frontier (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) = 0 := by
      rw [frontier_Ioo (by norm_num : (-1 / 2 : ℝ) < 1 / 2)]
      exact (Set.toFinite _).measure_zero MeasureTheory.volume
    rw [frontier_prod_eq]
    refine MeasureTheory.measure_union_null ?_ ?_
    · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, hfrI, mul_zero]
    · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, hfrI, zero_mul]
  have hbd : MeasureTheory.volume (frontier R) = 0 := by
    rw [hfr_eq]
    have hpre : Complex.equivRealProdCLM ⁻¹' frontier S =
        Complex.measurableEquivRealProd ⁻¹' frontier S := rfl
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      isClosed_frontier.measurableSet.nullMeasurableSet, hfrS_vol]
  have hvol : 2 * (MeasureTheory.volume R).toReal = 2 := by
    have hpre : R = Complex.measurableEquivRealProd ⁻¹' S := rfl
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioo]
    norm_num
  simpa only [hvol] using conjecture_1_2_addCircle_P hsub hbd

end DomainWitnesses

/-! ### Borel Null-Set Sharpness Counterexamples -/

section BorelSharpness

private lemma volume_addCircle_eq_volume_Ico {A : Set (AddCircle (2 * Real.pi))}
    (hA : MeasurableSet A) :
    MeasureTheory.volume A = MeasureTheory.volume
      {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (t : AddCircle (2 * Real.pi)) ∈ A} := by
  have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) 0
  rw [← hmp.measure_preimage hA.nullMeasurableSet,
    MeasureTheory.Measure.restrict_apply (AddCircle.measurable_mk' hA), zero_add, Set.inter_comm]
  exact MeasureTheory.measure_congr
    (Filter.EventuallyEqSet.inter MeasureTheory.Ico_ae_eq_Ioc.symm Filter.EventuallyEqSet.rfl)

/-- Borel-measurable null-set counterexample on `AddCircle (2 * Real.pi)`: there exists a
Borel-measurable subset $E \subseteq D$ with $\mathrm{vol}(E) = 0$ whose preimages on
`AddCircle (2 * Real.pi)` under both $x \mapsto P_k(e^{ix}) / \sqrt{2^{k+1}}$ and
$x \mapsto Q_k(e^{ix}) / \sqrt{2^{k+1}}$ have full measure $2\pi$ for every $k \in \mathbb{N}$, so
neither sequence converges to $2\,\mathrm{vol}(E) = 0$. -/
theorem erratum_conjecture_1_2_counterexample_addCircle :
    ∃ E : Set ℂ, MeasurableSet E ∧ E ⊆ Metric.ball (0 : ℂ) 1 ∧ MeasureTheory.volume E = 0 ∧
      (∀ k : ℕ, MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
          (Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E} =
        ENNReal.ofReal (2 * Real.pi)) ∧
      (∀ k : ℕ, MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
          (Polynomial.rudinShapiroQ k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E} =
        ENNReal.ofReal (2 * Real.pi)) ∧
      ¬ Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
          (Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E}).toReal)
        Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) ∧
      ¬ Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
          (Polynomial.rudinShapiroQ k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E}).toReal)
        Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) := by
  obtain ⟨E, hEmeas, hEsub, hEvol, hP_Ico, hQ_Ico, _, _⟩ :=
    Polynomial.exists_measurableSet_subset_ball_not_tendsto_montgomery
  have hP_circle : ∀ k : ℕ, MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
      (Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E} =
      ENNReal.ofReal (2 * Real.pi) := fun k ↦ by
    have hmeas : MeasurableSet {x : AddCircle (2 * Real.pi) |
        (Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E} :=
      hEmeas.preimage ((Polynomial.rudinShapiroP k).toAddCircle.continuous.div_const _).measurable
    rw [volume_addCircle_eq_volume_Ico hmeas]
    simpa only [Set.mem_ofPred_eq, Polynomial.toAddCircle_coe_eq_eval_exp,
      ← Polynomial.rudinShapiroNormP_def] using hP_Ico k
  have hQ_circle : ∀ k : ℕ, MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
      (Polynomial.rudinShapiroQ k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E} =
      ENNReal.ofReal (2 * Real.pi) := fun k ↦ by
    have hmeas : MeasurableSet {x : AddCircle (2 * Real.pi) |
        (Polynomial.rudinShapiroQ k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E} :=
      hEmeas.preimage ((Polynomial.rudinShapiroQ k).toAddCircle.continuous.div_const _).measurable
    rw [volume_addCircle_eq_volume_Ico hmeas]
    simpa only [Set.mem_ofPred_eq, Polynomial.toAddCircle_coe_eq_eval_exp,
      ← Polynomial.rudinShapiroNormQ_def] using hQ_Ico k
  refine ⟨E, hEmeas, hEsub, hEvol, hP_circle, hQ_circle, ?_, ?_⟩
  · simp_rw [hP_circle, hEvol, ENNReal.toReal_zero, mul_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, tendsto_const_nhds_iff]
    exact Real.two_pi_pos.ne'
  · simp_rw [hQ_circle, hEvol, ENNReal.toReal_zero, mul_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, tendsto_const_nhds_iff]
    exact Real.two_pi_pos.ne'

/-- Refutation of the literal Borel-measurable formulation of Montgomery's conjecture on
`AddCircle (2 * Real.pi)` without the Jordan-measurability condition `volume (frontier E) = 0`. -/
theorem not_conjecture_1_2_literal_addCircle :
    ¬ ∀ E : Set ℂ, MeasurableSet E → E ⊆ Metric.ball (0 : ℂ) 1 →
      Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
          (Polynomial.rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E}).toReal)
        Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) := by
  intro h
  obtain ⟨E, hEmeas, hEsub, _, _, _, hnotP, _⟩ := erratum_conjecture_1_2_counterexample_addCircle
  exact hnotP (h E hEmeas hEsub)

/-- Refutation of the literal Borel-measurable formulation of Montgomery's conjecture on `[0, 2π)`
without the Jordan-measurability condition `volume (frontier E) = 0`. -/
theorem not_conjecture_1_2_literal_Ico :
    ¬ ∀ E : Set ℂ, MeasurableSet E → E ⊆ Metric.ball (0 : ℂ) 1 →
      Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
          Polynomial.rudinShapiroNormP k t ∈ E}).toReal)
        Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) := by
  intro h
  obtain ⟨E, hEmeas, hEsub, _, _, _, hnotP, _⟩ :=
    Polynomial.exists_measurableSet_subset_ball_not_tendsto_montgomery
  exact hnotP (h E hEmeas hEsub)

end BorelSharpness

end Papers.arxiv_1802_02906
