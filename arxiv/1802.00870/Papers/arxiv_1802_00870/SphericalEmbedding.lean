module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Siniša Miličić, "Box counting dimensions of generalised fractal nests", arXiv:1802.00870 (v1),
https://arxiv.org/abs/1802.00870 (DOI: https://doi.org/10.1016/j.chaos.2018.05.025). Original
paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.MeasureTheory.Geometric.MinkowskiContent.UnitCube

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spherical Coordinate Charts and Bi-Lipschitz Cube Embeddings into Unit Spheres

This module constructs the $n$-dimensional spherical coordinate parametrization
$\Phi_{n-1} : \mathbb{R}^{n-1} \to \mathbb{S}^{n-1} \subseteq \mathbb{R}^n$
(`Papers.arxiv_1802_00870.sphericalChart`), verifies its unit-norm property and global Lipschitz
continuity, exhibits a concrete non-injectivity counterexample on the unshifted unit square
$[0, 1]^2 \subseteq \mathbb{R}^2$, proves quantitative bi-Lipschitz distortion bounds on the
interior cube $[1/2, 3/2]^{n-1}$ (and on $[0, \pi/2]$ for the planar circle chart `circleChart`),
and constructs bi-Lipschitz embeddings of unit $m$-cubes ($m < n$) into $\mathbb{S}^{n-1}$
(`Papers.arxiv_1802_00870.sphereEmbeddedUnitCube`) preserving $m$-dimensional Minkowski
non-degeneracy and box-counting dimension.

## Main declarations

- `Papers.arxiv_1802_00870.sphericalChart`, `Papers.arxiv_1802_00870.norm_sphericalChart`,
  `Papers.arxiv_1802_00870.sphericalChart_mem_sphere`,
  `Papers.arxiv_1802_00870.sphericalChart_lipschitz`: hyperspherical coordinate parametrization
  into `EuclideanSpace ℝ (Fin n)`, unit-norm identity on $\mathbb{S}^{n-1}$, and global Lipschitz
  continuity.
- `Papers.arxiv_1802_00870.sphericalChart_three_not_injOn_unitCube`: non-injectivity of
  `sphericalChart 3` on the unshifted unit square $[0, 1]^2$ due to polar collapse at $x_0 = 0$.
- `Papers.arxiv_1802_00870.sphericalChart_biLipschitzOnWith_Icc`: quantitative bi-Lipschitz
  embedding of $[1/2, 3/2]^{n-1}$ into $\mathbb{S}^{n-1} \subseteq \mathbb{R}^n$ for `1 ≤ n`.
- `Papers.arxiv_1802_00870.circleChart`, `Papers.arxiv_1802_00870.circleChart_apply`,
  `Papers.arxiv_1802_00870.circleChart_mem_sphere`,
  `Papers.arxiv_1802_00870.circleChart_biLipschitzOnWith_Icc_zero_pi_div_two`: planar circle
  parametrization $\theta \mapsto (\cos \theta, \sin \theta)$ and its bi-Lipschitz bound on
  $[0, \pi/2]$.
- `Papers.arxiv_1802_00870.shiftedUnitCube`,
  `Papers.arxiv_1802_00870.shiftedUnitCube_subset_Icc`,
  `Papers.arxiv_1802_00870.isometry_translate_embeddedUnitCube`,
  `Papers.arxiv_1802_00870.isMinkowskiNonDegenerate_shiftedUnitCube`,
  `Papers.arxiv_1802_00870.sphereEmbeddedUnitCube`,
  `Papers.arxiv_1802_00870.sphereEmbeddedUnitCube_subset_sphere`,
  `Papers.arxiv_1802_00870.isMinkowskiNonDegenerate_sphereEmbeddedUnitCube`,
  `Papers.arxiv_1802_00870.upperBoxDim_sphereEmbeddedUnitCube`,
  `Papers.arxiv_1802_00870.lowerBoxDim_sphereEmbeddedUnitCube`: shifted unit $m$-cube in
  $[1/2, 3/2]^d$, its spherical image in $\mathbb{S}^{n-1}$ for `m < n`, Minkowski non-degeneracy,
  and box-counting dimension equal to `m`.

## Source correspondence

Corresponds to `nests1.tex` (`arXiv:1802.00870v1`):
- Section 3.1 (`Mapping m-cubes to m-spheres`, lines 307–324): `sphericalChart`,
  `norm_sphericalChart`, `sphericalChart_lipschitz`, `sphericalChart_three_not_injOn_unitCube`,
  `sphericalChart_biLipschitzOnWith_Icc`, `shiftedUnitCube`, `sphereEmbeddedUnitCube`,
  `sphereEmbeddedUnitCube_subset_sphere`, `isMinkowskiNonDegenerate_sphereEmbeddedUnitCube`,
  `upperBoxDim_sphereEmbeddedUnitCube`, `lowerBoxDim_sphereEmbeddedUnitCube`.
- Section 3.2 (`(α, β)-bi-fractals`, lines 327–330): `circleChart`, `circleChart_apply`,
  `circleChart_mem_sphere`, `circleChart_biLipschitzOnWith_Icc_zero_pi_div_two`.

## Formalization Notes

- Section 3.1 of `nests1.tex` (`arXiv:1802.00870v1`, lines 309–320) states that the spherical
  coordinate chart $\Phi_{n-1}$ is bi-Lipschitz on the unshifted unit $m$-cube
  $[0, 1]^m \times \{0\}^{n-m}$. When $m \ge 2$, the face $\{x_1 = 0\}$ collapses to the north
  pole (`sphericalChart_three_not_injOn_unitCube`), so `sphereEmbeddedUnitCube` embeds the
  isometrically shifted interior cube $[1/2, 3/2]^m \times \{1/2\}^{n-1-m}$.
-/

@[expose] public section

open MeasureTheory Metric Set NNReal
open scoped ENNReal Topology

namespace Papers.arxiv_1802_00870

/-! ### Spherical Coordinate Parametrization -/

section SphericalChart

/-- The $n$-dimensional spherical coordinate parametrization
$\Phi_{n-1} : \mathbb{R}^{n-1} \to \mathbb{R}^n$ mapping $(x_0, \dots, x_{n-2})$ to
$(\cos x_0, \sin x_0 \cos x_1, \dots, \sin x_0 \cdots \sin x_{n-2})$ for $n \ge 2$, to $(1)$ for
$n = 1$, and to $0$ for $n = 0$. -/
noncomputable def sphericalChart : (n : ℕ) → (Fin (n - 1) → ℝ) → EuclideanSpace ℝ (Fin n)
  | 0, _ => 0
  | 1, _ => WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
  | n + 2, x =>
    WithLp.toLp 2 (fun i : Fin (n + 2) ↦
      (∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) < (i : ℕ)), Real.sin (x j)) *
        (if h : (i : ℕ) < n + 1 then Real.cos (x ⟨i, h⟩) else 1))

private lemma sphericalChart_succ_zero (m : ℕ) (x : Fin (m + 1) → ℝ) :
    sphericalChart (m + 2) x 0 = Real.cos (x 0) := by
  simp [sphericalChart]

private lemma sphericalChart_succ_succ (m : ℕ) (x : Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    sphericalChart (m + 2) x r.succ =
      Real.sin (x 0) * sphericalChart (m + 1) (fun j : Fin m ↦ x j.succ) r := by
  cases m with
  | zero =>
    fin_cases r
    simp [sphericalChart]
  | succ k =>
    simp only [sphericalChart, PiLp.toLp_apply, Fin.val_succ, Nat.add_lt_add_iff_right]
    have hfilt :
        Finset.univ.filter (fun j : Fin (k + 2) ↦ (j : ℕ) < (r : ℕ) + 1) =
          insert 0 ((Finset.univ.filter (fun j : Fin (k + 1) ↦ (j : ℕ) < (r : ℕ))).map
            ⟨Fin.succ, Fin.succ_injective (k + 1)⟩) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro i
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk, Fin.succ_ne_zero, false_or, Fin.succ_inj,
          exists_eq_right, Fin.val_succ]
        omega
    have hnotmem :
        (0 : Fin (k + 2)) ∉ (Finset.univ.filter (fun j : Fin (k + 1) ↦ (j : ℕ) < (r : ℕ))).map
          ⟨Fin.succ, Fin.succ_injective (k + 1)⟩ := by
      simp
    rw [hfilt, Finset.prod_insert hnotmem, Finset.prod_map, Function.Embedding.coeFn_mk, mul_assoc]
    rfl

/-- Every point in the image of `sphericalChart n` for `1 ≤ n` has unit Euclidean norm. -/
theorem norm_sphericalChart {n : ℕ} (hn : 1 ≤ n) (x : Fin (n - 1) → ℝ) :
    ‖sphericalChart n x‖ = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [EuclideanSpace.norm_eq]
      simp [sphericalChart]
    | succ k =>
      have hsq : ‖sphericalChart (k + 2) x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_succ]
        simp only [Real.norm_eq_abs, sq_abs, sphericalChart_succ_zero, sphericalChart_succ_succ,
          mul_pow, ← Finset.mul_sum]
        have hih := ih (by omega) (fun j : Fin k ↦ x j.succ)
        have hsum :
            ∑ i : Fin (k + 1), (sphericalChart (k + 1) (fun j : Fin k ↦ x j.succ) i) ^ 2 = 1 := by
          have h1 := congrArg (fun t : ℝ ↦ t ^ 2) hih
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
          simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h1
        rw [hsum, mul_one, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (sphericalChart (k + 2) x)]

/-- Every point in the image of `sphericalChart n` for `1 ≤ n` lies on the unit sphere
`Metric.sphere 0 1`. -/
theorem sphericalChart_mem_sphere {n : ℕ} (hn : 1 ≤ n) (x : Fin (n - 1) → ℝ) :
    sphericalChart n x ∈ Metric.sphere 0 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_sphericalChart hn x)

private lemma sphericalChart_lipschitz_succ (m : ℕ) :
    LipschitzWith (2 * m) (fun x : Fin m → ℝ ↦ sphericalChart (m + 1) x) := by
  induction m with
  | zero =>
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp [sphericalChart]
  | succ k ih =>
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    let x' : Fin k → ℝ := fun j ↦ x j.succ
    let y' : Fin k → ℝ := fun j ↦ y j.succ
    let u := sphericalChart (k + 1) x'
    let v := sphericalChart (k + 1) y'
    have hx0y0 : |x 0 - y 0| ≤ dist x y := by
      simpa only [Real.dist_eq] using dist_le_pi_dist x y 0
    have hx'y' : dist x' y' ≤ dist x y := by
      rw [dist_pi_le_iff dist_nonneg]
      intro j
      exact dist_le_pi_dist x y j.succ
    have hcos : |Real.cos (x 0) - Real.cos (y 0)| ≤ dist x y := by
      have h := Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
      exact h.trans hx0y0
    have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ dist x y := by
      have h := Real.lipschitzWith_sin.dist_le_mul (x 0) (y 0)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
      exact h.trans hx0y0
    have huv : ‖u - v‖ ≤ (2 * (k : ℝ)) * dist x y := by
      rw [← dist_eq_norm]
      exact (ih.dist_le_mul x' y').trans
        (mul_le_mul_of_nonneg_left hx'y' (by positivity))
    have hv_norm : ‖v‖ = 1 := norm_sphericalChart (n := k + 1) (by omega) y'
    have htail :
        ‖Real.sin (x 0) • u - Real.sin (y 0) • v‖ ≤ (2 * (k : ℝ) + 1) * dist x y := by
      have hdecomp :
          Real.sin (x 0) • u - Real.sin (y 0) • v =
            Real.sin (x 0) • (u - v) + (Real.sin (x 0) - Real.sin (y 0)) • v := by
        rw [smul_sub, sub_smul]
        abel
      calc
        ‖Real.sin (x 0) • u - Real.sin (y 0) • v‖
            ≤ ‖Real.sin (x 0) • (u - v)‖ + ‖(Real.sin (x 0) - Real.sin (y 0)) • v‖ := by
              rw [hdecomp]
              exact norm_add_le _ _
        _ = |Real.sin (x 0)| * ‖u - v‖ + |Real.sin (x 0) - Real.sin (y 0)| * ‖v‖ := by
              simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ((2 * (k : ℝ)) * dist x y) + dist x y * 1 := by
              gcongr
              · exact Real.abs_sin_le_one (x 0)
              · exact hv_norm.le
        _ = (2 * (k : ℝ) + 1) * dist x y := by ring
    have hdist_sq :
        dist (sphericalChart (k + 2) x) (sphericalChart (k + 2) y) ^ 2 ≤
          (((2 * (k + 1 : ℕ) : ℝ≥0) : ℝ) * dist x y) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_succ]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sphericalChart_succ_zero,
        sphericalChart_succ_succ]
      have htail_sq :
          ∑ r : Fin (k + 1), (Real.sin (x 0) * u r - Real.sin (y 0) * v r) ^ 2 =
            ‖Real.sin (x 0) • u - Real.sin (y 0) • v‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs]
      rw [htail_sq]
      have h1 : (Real.cos (x 0) - Real.cos (y 0)) ^ 2 ≤ dist x y ^ 2 :=
        sq_le_sq.mpr (by simpa only [abs_abs, abs_of_nonneg dist_nonneg] using hcos)
      have h2 :
          ‖Real.sin (x 0) • u - Real.sin (y 0) • v‖ ^ 2 ≤
            ((2 * (k : ℝ) + 1) * dist x y) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
          exact htail)
      have hd_sq : 0 ≤ dist x y ^ 2 := sq_nonneg _
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      nlinarith
    exact le_of_sq_le_sq hdist_sq (by positivity)

/-- `sphericalChart n` is globally `2 * (n - 1)`-Lipschitz on `Fin (n - 1) → ℝ`. -/
theorem sphericalChart_lipschitz (n : ℕ) :
    LipschitzWith (2 * (n - 1)) (sphericalChart n) := by
  cases n with
  | zero =>
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp [sphericalChart]
  | succ m =>
    rw [show (2 * (((m + 1 : ℕ) : ℝ≥0) - 1) : ℝ≥0) = 2 * (m : ℝ≥0) by simp]
    exact sphericalChart_lipschitz_succ m

end SphericalChart

/-! ### Non-Injectivity on the Unshifted Unit Cube -/

section UnshiftedCubeCounterexample

/-- On the unshifted unit square $[0, 1]^2 \subseteq \mathbb{R}^2$, `sphericalChart 3` collapses
$(0, 0) \ne (0, 1)$ to the north pole $(1, 0, 0)$, so it is neither injective nor bi-Lipschitz
there. -/
theorem sphericalChart_three_not_injOn_unitCube :
    ¬ Set.InjOn (sphericalChart 3) (WithLp.ofLp '' MeasureTheory.embeddedUnitCube 2 2) := by
  intro hinj
  let x : Fin 2 → ℝ := fun _ ↦ 0
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hx_mem : x ∈ WithLp.ofLp '' MeasureTheory.embeddedUnitCube 2 2 := by
    refine ⟨0, MeasureTheory.zero_mem_embeddedUnitCube 2 2, rfl⟩
  have hy_mem : y ∈ WithLp.ofLp '' MeasureTheory.embeddedUnitCube 2 2 := by
    refine ⟨WithLp.toLp 2 y, fun i ↦ ?_, rfl⟩
    fin_cases i <;> simp [y]
  have hxy_eq : sphericalChart 3 x = sphericalChart 3 y := by
    ext i
    fin_cases i
    · simp [sphericalChart, x, y]
    · simp [sphericalChart, x, y, Finset.prod_filter, Fin.prod_univ_two]
    · simp [sphericalChart, x, y, Finset.prod_filter, Fin.prod_univ_two]
  have hne : x ≠ y := by
    intro h
    have h1 := congrFun h 1
    simp [x, y] at h1
  exact hne (hinj hx_mem hy_mem hxy_eq)

end UnshiftedCubeCounterexample

/-! ### Quantitative Bi-Lipschitz Bounds on Interior Boxes and the Quarter Circle -/

section BiLipschitzCharts

private lemma sin_half_pos : 0 < Real.sin (1 / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_d2])

private lemma sin_half_le_sin_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    Real.sin (1 / 2) ≤ Real.sin t :=
  Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_gt_d2]) (by linarith [Real.pi_gt_d2, ht.2]) ht.1

private lemma sin_half_mul_abs_sub_le_abs_cos_sub {x y : ℝ}
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) (hy : y ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    Real.sin (1 / 2) * |x - y| ≤ |Real.cos x - Real.cos y| := by
  have hord : ∀ a b : ℝ, a ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) → b ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) →
      a < b → Real.sin (1 / 2) * (b - a) ≤ Real.cos a - Real.cos b := by
    intro a b ha hb hab
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t ↦ -Real.sin t) hab
      Real.continuous_cos.continuousOn (fun t _ ↦ Real.hasDerivAt_cos t)
    have hcos_eq : Real.cos a - Real.cos b = Real.sin c * (b - a) := by
      have h1 : -Real.sin c * (b - a) = Real.cos b - Real.cos a := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
      linarith
    have hc_mem : c ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) :=
      ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
    rw [hcos_eq]
    exact mul_le_mul_of_nonneg_right (sin_half_le_sin_of_mem_Icc hc_mem) (sub_nonneg.mpr hab.le)
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt)]
    exact (hord x y hx hy hlt).trans (le_abs_self _)
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact (hord y x hy hx hgt).trans (by rw [abs_sub_comm]; exact le_abs_self _)

private noncomputable def sphericalChartAntilipConst : ℕ → ℝ≥0
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    ⟨(Real.sin (1 / 2))⁻¹, inv_nonneg.mpr sin_half_pos.le⟩ *
      ⟨1 + (Real.sin (1 / 2))⁻¹, add_nonneg zero_le_one (inv_nonneg.mpr sin_half_pos.le)⟩ *
      (sphericalChartAntilipConst (k + 1) + 1)

private lemma sphericalChartAntilipConst_pos (n : ℕ) : 0 < sphericalChartAntilipConst n := by
  induction n with
  | zero => exact zero_lt_one
  | succ m ih =>
    cases m with
    | zero => exact zero_lt_one
    | succ k =>
      dsimp only [sphericalChartAntilipConst]
      refine mul_pos (mul_pos ?_ ?_) (add_pos ih zero_lt_one)
      · exact NNReal.coe_pos.mp (inv_pos.mpr sin_half_pos)
      · exact NNReal.coe_pos.mp
          (add_pos_of_pos_of_nonneg zero_lt_one (inv_nonneg.mpr sin_half_pos.le))

private lemma sphericalChart_antilipschitzOnWith_Icc_succ (m : ℕ) :
    AntilipschitzOnWith (sphericalChartAntilipConst (m + 1))
      (fun x : Fin m → ℝ ↦ sphericalChart (m + 1) x)
      (Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (1 / 2 : ℝ) (3 / 2))) := by
  rw [antilipschitzOnWith_iff_le_mul_dist]
  induction m with
  | zero =>
    intro x _ y _
    have hxy : x = y := Subsingleton.elim x y
    simp [hxy]
  | succ k ih =>
    intro x hx y hy
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left] at hx hy
    let x' : Fin k → ℝ := fun j ↦ x j.succ
    let y' : Fin k → ℝ := fun j ↦ y j.succ
    let u := sphericalChart (k + 1) x'
    let v := sphericalChart (k + 1) y'
    let D := dist (sphericalChart (k + 2) x) (sphericalChart (k + 2) y)
    let s := Real.sin (1 / 2)
    have hs : 0 < s := sin_half_pos
    have hD_sq :
        D ^ 2 = (Real.cos (x 0) - Real.cos (y 0)) ^ 2 +
          ‖Real.sin (x 0) • u - Real.sin (y 0) • v‖ ^ 2 := by
      dsimp only [D]
      rw [dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_succ]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sphericalChart_succ_zero,
        sphericalChart_succ_succ]
      congr 1
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [u, v, x', y']
    have hcos_le_D : |Real.cos (x 0) - Real.cos (y 0)| ≤ D := by
      have h1 : (Real.cos (x 0) - Real.cos (y 0)) ^ 2 ≤ D ^ 2 := by
        linarith [hD_sq, sq_nonneg ‖Real.sin (x 0) • u - Real.sin (y 0) • v‖]
      rw [← sq_abs] at h1
      exact le_of_sq_le_sq h1 dist_nonneg
    have htail_le_D : ‖Real.sin (x 0) • u - Real.sin (y 0) • v‖ ≤ D := by
      have h1 : ‖Real.sin (x 0) • u - Real.sin (y 0) • v‖ ^ 2 ≤ D ^ 2 := by
        linarith [hD_sq, sq_nonneg (Real.cos (x 0) - Real.cos (y 0))]
      exact le_of_sq_le_sq h1 dist_nonneg
    have hx0y0 : |x 0 - y 0| ≤ s⁻¹ * D := by
      have h1 : s * |x 0 - y 0| ≤ D :=
        (sin_half_mul_abs_sub_le_abs_cos_sub (hx 0) (hy 0)).trans hcos_le_D
      calc
        |x 0 - y 0| = s⁻¹ * (s * |x 0 - y 0|) := by field_simp [hs.ne']
        _ ≤ s⁻¹ * D := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs.le)
    have hsin_diff : |Real.sin (x 0) - Real.sin (y 0)| ≤ s⁻¹ * D := by
      have h1 := Real.lipschitzWith_sin.dist_le_mul (x 0) (y 0)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
      exact h1.trans hx0y0
    have hv_norm : ‖v‖ = 1 := norm_sphericalChart (n := k + 1) (by omega) y'
    have hsin_x0 : s ≤ Real.sin (x 0) := sin_half_le_sin_of_mem_Icc (hx 0)
    have huv_norm : ‖u - v‖ ≤ s⁻¹ * (1 + s⁻¹) * D := by
      have hdecomp :
          Real.sin (x 0) • (u - v) =
            (Real.sin (x 0) • u - Real.sin (y 0) • v) -
              (Real.sin (x 0) - Real.sin (y 0)) • v := by
        rw [smul_sub, sub_smul]
        abel
      have htri : s * ‖u - v‖ ≤ D + s⁻¹ * D := by
        calc
          s * ‖u - v‖ ≤ Real.sin (x 0) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right hsin_x0 (norm_nonneg _)
          _ = ‖Real.sin (x 0) • (u - v)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs.trans_le hsin_x0)]
          _ ≤ ‖Real.sin (x 0) • u - Real.sin (y 0) • v‖ +
                ‖(Real.sin (x 0) - Real.sin (y 0)) • v‖ := by
            rw [hdecomp]
            exact norm_sub_le _ _
          _ = ‖Real.sin (x 0) • u - Real.sin (y 0) • v‖ +
                |Real.sin (x 0) - Real.sin (y 0)| * ‖v‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
          _ ≤ D + s⁻¹ * D * 1 := by gcongr; exact hv_norm.le
          _ = D + s⁻¹ * D := by ring
      calc
        ‖u - v‖ = s⁻¹ * (s * ‖u - v‖) := by field_simp [hs.ne']
        _ ≤ s⁻¹ * (D + s⁻¹ * D) := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hs.le)
        _ = s⁻¹ * (1 + s⁻¹) * D := by ring
    have hx'y' : dist x' y' ≤ (sphericalChartAntilipConst (k + 1) : ℝ) * (s⁻¹ * (1 + s⁻¹) * D) := by
      have h1 := ih x' (fun j _ ↦ hx j.succ) y' (fun j _ ↦ hy j.succ)
      rw [dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left huv_norm (NNReal.coe_nonneg _))
    have hK_coe :
        (sphericalChartAntilipConst (k + 2) : ℝ) =
          s⁻¹ * (1 + s⁻¹) * ((sphericalChartAntilipConst (k + 1) : ℝ) + 1) := by
      simp only [sphericalChartAntilipConst, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, s]
      rfl
    rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
    intro i
    refine Fin.cases ?_ ?_ i
    · rw [Real.dist_eq, hK_coe]
      have h1 : 1 ≤ (1 + s⁻¹) * ((sphericalChartAntilipConst (k + 1) : ℝ) + 1) := by
        nlinarith [inv_nonneg.mpr hs.le, NNReal.coe_nonneg (sphericalChartAntilipConst (k + 1))]
      calc
        |x 0 - y 0| ≤ s⁻¹ * D := hx0y0
        _ = s⁻¹ * 1 * D := by ring
        _ ≤ s⁻¹ * ((1 + s⁻¹) * ((sphericalChartAntilipConst (k + 1) : ℝ) + 1)) * D := by
          gcongr
        _ = s⁻¹ * (1 + s⁻¹) * ((sphericalChartAntilipConst (k + 1) : ℝ) + 1) * D := by ring
    · intro j
      rw [hK_coe]
      have hstep : dist (x j.succ) (y j.succ) ≤ dist x' y' := dist_le_pi_dist x' y' j
      calc
        dist (x j.succ) (y j.succ)
            ≤ (sphericalChartAntilipConst (k + 1) : ℝ) * (s⁻¹ * (1 + s⁻¹) * D) :=
              hstep.trans hx'y'
        _ ≤ ((sphericalChartAntilipConst (k + 1) : ℝ) + 1) * (s⁻¹ * (1 + s⁻¹) * D) := by
              gcongr
              linarith
        _ = s⁻¹ * (1 + s⁻¹) * ((sphericalChartAntilipConst (k + 1) : ℝ) + 1) * D := by ring

/-- For every `1 ≤ n`, `sphericalChart n` is quantitatively bi-Lipschitz on the coordinate cube
$[1/2, 3/2]^{n-1} \subseteq \mathbb{R}^{n-1}$ with explicit strictly positive constants. -/
theorem sphericalChart_biLipschitzOnWith_Icc {n : ℕ} (hn : 1 ≤ n) :
    ∃ K₁ K₂ : ℝ≥0, 0 < K₁ ∧ 0 < K₂ ∧
      BiLipschitzOnWith K₁ K₂ (sphericalChart n)
        (Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (1 / 2 : ℝ) (3 / 2))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨sphericalChartAntilipConst (m + 1), 2 * m + 1,
    sphericalChartAntilipConst_pos (m + 1), by positivity, ?_⟩
  exact ⟨sphericalChart_antilipschitzOnWith_Icc_succ m,
    (sphericalChart_lipschitz (m + 1)).lipschitzOnWith.weaken (by simp)⟩

/-- Planar circle parametrization $\Phi_1(\theta) = (\cos \theta, \sin \theta)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circleChart (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  sphericalChart 2 (fun _ ↦ θ)

/-- Coordinate evaluation of `circleChart`. -/
@[simp]
theorem circleChart_apply (θ : ℝ) :
    circleChart θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  ext i
  fin_cases i <;> simp [circleChart, sphericalChart]

/-- Every point `circleChart θ` lies on the unit circle `Metric.sphere 0 1`. -/
theorem circleChart_mem_sphere (θ : ℝ) :
    circleChart θ ∈ Metric.sphere 0 1 :=
  sphericalChart_mem_sphere (by norm_num) (fun _ ↦ θ)

/-- `circleChart` is `(2, 2)`-bi-Lipschitz on the first-quadrant angle interval $[0, \pi/2]$. -/
theorem circleChart_biLipschitzOnWith_Icc_zero_pi_div_two :
    BiLipschitzOnWith 2 2 circleChart (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
  have hlip : LipschitzWith 2 circleChart := by
    have h1 := (sphericalChart_lipschitz 2).comp
      (LipschitzWith.of_dist_le_mul (K := 1) (f := fun (θ : ℝ) (_ : Fin 1) ↦ θ) fun θ₁ θ₂ ↦ by
        rw [dist_pi_le_iff (by simp)]
        intro _
        simp)
    have hK : (2 * (((2 : ℕ) : ℝ≥0) - 1) : ℝ≥0) = 2 := by ext; norm_num
    rw [mul_one, hK] at h1
    exact h1
  refine ⟨?_, hlip.lipschitzOnWith⟩
  rw [antilipschitzOnWith_iff_le_mul_dist]
  have hord : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) (Real.pi / 2) →
      b ∈ Set.Icc (0 : ℝ) (Real.pi / 2) →
      a ≤ b → b - a ≤ 2 * dist (circleChart a) (circleChart b) := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.sin t - Real.cos t)
        (fun t ↦ Real.cos t + Real.sin t) hlt
        (Real.continuous_sin.sub Real.continuous_cos).continuousOn
        (fun t _ ↦ by
          simpa [sub_neg_eq_add] using (Real.hasDerivAt_sin t).fun_sub (Real.hasDerivAt_cos t))
      have hc_mem : c ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
      have hcos_nn : 0 ≤ Real.cos c :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hc_mem.1], hc_mem.2⟩
      have hsin_nn : 0 ≤ Real.sin c :=
        Real.sin_nonneg_of_mem_Icc ⟨hc_mem.1, by linarith [Real.pi_pos, hc_mem.2]⟩
      have hderiv_ge : 1 ≤ Real.cos c + Real.sin c := by
        have h1 : Real.cos c ^ 2 ≤ Real.cos c := by nlinarith [Real.cos_le_one c]
        have h2 : Real.sin c ^ 2 ≤ Real.sin c := by nlinarith [Real.sin_le_one c]
        nlinarith [Real.sin_sq_add_cos_sq c]
      have hdiff_ge : b - a ≤ (Real.sin b - Real.cos b) - (Real.sin a - Real.cos a) := by
        have h1 : (Real.cos c + Real.sin c) * (b - a) =
            (Real.sin b - Real.cos b) - (Real.sin a - Real.cos a) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        nlinarith
      have hdist_sq :
          dist (circleChart a) (circleChart b) ^ 2 =
            (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have hd_nn : 0 ≤ dist (circleChart a) (circleChart b) := dist_nonneg
      have hsq_bound :
          ((Real.sin b - Real.cos b) - (Real.sin a - Real.cos a)) ^ 2 ≤
            (2 * dist (circleChart a) (circleChart b)) ^ 2 := by
        rw [mul_pow, hdist_sq]
        have h1 :
            ((Real.sin b - Real.cos b) - (Real.sin a - Real.cos a)) ^ 2 ≤
              2 * ((Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2) := by
          nlinarith [sq_nonneg ((Real.cos a - Real.cos b) + (Real.sin a - Real.sin b))]
        nlinarith [sq_nonneg (Real.cos a - Real.cos b), sq_nonneg (Real.sin a - Real.sin b)]
      nlinarith
  intro θ₁ hθ₁ θ₂ hθ₂
  rcases le_total θ₁ θ₂ with hle | hge
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact hord θ₁ θ₂ hθ₁ hθ₂ hle
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge), dist_comm]
    exact hord θ₂ θ₁ hθ₂ hθ₁ hge

end BiLipschitzCharts

/-! ### Shifted Unit Cubes and Spherical Cube Embeddings -/

section SphericalCubeEmbedding

/-- The unit $m$-cube shifted into the interior box $[1/2, 3/2]^d \subseteq \mathbb{R}^d$,
obtained by translating `MeasureTheory.embeddedUnitCube m d` by `(1/2, ..., 1/2)`. -/
noncomputable def shiftedUnitCube (m d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun x : EuclideanSpace ℝ (Fin d) ↦ x + WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))) ''
    MeasureTheory.embeddedUnitCube m d

/-- Translation by `(1/2, ..., 1/2)` in `EuclideanSpace ℝ (Fin d)` is an isometry. -/
theorem isometry_translate_embeddedUnitCube (d : ℕ) :
    Isometry
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x + WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))) :=
  isometry_add_right (WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)))

/-- Coordinatewise inclusion of `shiftedUnitCube m d` into the interior box $[1/2, 3/2]^d$. -/
theorem shiftedUnitCube_subset_Icc (m d : ℕ) :
    WithLp.ofLp '' shiftedUnitCube m d ⊆
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (1 / 2 : ℝ) (3 / 2)) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i _
  have hxi := hx i
  dsimp only [WithLp.ofLp_add, WithLp.ofLp_toLp, Pi.add_apply]
  split_ifs at hxi with hi
  · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  · rw [hxi]
    norm_num

/-- For `m ≤ d`, `shiftedUnitCube m d` is $m$-dimensional Minkowski non-degenerate. -/
theorem isMinkowskiNonDegenerate_shiftedUnitCube {m d : ℕ} (hmd : m ≤ d) :
    IsMinkowskiNonDegenerate (m : ℝ) (shiftedUnitCube m d) :=
  ((isometry_translate_embeddedUnitCube d).biLipschitzOnWith.isMinkowskiNonDegenerate_image_iff
    zero_lt_one zero_lt_one).mpr (MeasureTheory.isMinkowskiNonDegenerate_embeddedUnitCube hmd)

/-- The image of the shifted unit $m$-cube in $[1/2, 3/2]^{n-1}$ under the spherical coordinate
chart $\Phi_{n-1} : \mathbb{R}^{n-1} \to \mathbb{S}^{n-1} \subseteq \mathbb{R}^n$. -/
noncomputable def sphereEmbeddedUnitCube (m n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  sphericalChart n '' (WithLp.ofLp '' shiftedUnitCube m (n - 1))

/-- For `1 ≤ n`, `sphereEmbeddedUnitCube m n` is a subset of the unit sphere `Metric.sphere 0 1`. -/
theorem sphereEmbeddedUnitCube_subset_sphere {m n : ℕ} (hn : 1 ≤ n) :
    sphereEmbeddedUnitCube m n ⊆ Metric.sphere 0 1 := by
  rintro _ ⟨x, _, rfl⟩
  exact sphericalChart_mem_sphere hn x

private lemma biLipschitzWith_ofLp (d : ℕ) :
    BiLipschitzWith ((d : ℝ≥0) + 1) 1 (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) := by
  rw [biLipschitzWith_iff_dist]
  intro x y
  constructor
  · have hsum : dist x y ^ 2 ≤ (((d : ℝ) + 1) * dist (WithLp.ofLp x) (WithLp.ofLp y)) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hterm :
          ∀ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ dist (WithLp.ofLp x) (WithLp.ofLp y) ^ 2 := fun i ↦ by
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have hi : |WithLp.ofLp x i - WithLp.ofLp y i| ≤ dist (WithLp.ofLp x) (WithLp.ofLp y) := by
          simpa only [Real.dist_eq] using dist_le_pi_dist (WithLp.ofLp x) (WithLp.ofLp y) i
        rw [← sq_abs (WithLp.ofLp x i - WithLp.ofLp y i)]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      calc
        ∑ i : Fin d, ‖(x - y) i‖ ^ 2
            ≤ ∑ _i : Fin d, dist (WithLp.ofLp x) (WithLp.ofLp y) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (d : ℝ) * dist (WithLp.ofLp x) (WithLp.ofLp y) ^ 2 := by simp
        _ ≤ (((d : ℝ) + 1) * dist (WithLp.ofLp x) (WithLp.ofLp y)) ^ 2 := by
              nlinarith [sq_nonneg (dist (WithLp.ofLp x) (WithLp.ofLp y)),
                (Nat.cast_nonneg (α := ℝ) d)]
    push_cast
    exact le_of_sq_le_sq hsum (by positivity)
  · rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    rw [Real.dist_eq, dist_eq_norm]
    have hsq : |WithLp.ofLp x i - WithLp.ofLp y i| ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), sq_abs]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact Finset.single_le_sum (f := fun j : Fin d ↦ (WithLp.ofLp x j - WithLp.ofLp y j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- For `m < n`, `sphereEmbeddedUnitCube m n` is $m$-dimensional Minkowski non-degenerate in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isMinkowskiNonDegenerate_sphereEmbeddedUnitCube {m n : ℕ} (hmn : m < n) :
    IsMinkowskiNonDegenerate (m : ℝ) (sphereEmbeddedUnitCube m n) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hchart⟩ := sphericalChart_biLipschitzOnWith_Icc (by omega : 1 ≤ n)
  have hchart_cube := hchart.mono (shiftedUnitCube_subset_Icc m (n - 1))
  have hcomp :
      BiLipschitzOnWith (((n - 1 : ℕ) + 1) * K₁) (K₂ * 1)
        (sphericalChart n ∘ WithLp.ofLp) (shiftedUnitCube m (n - 1)) :=
    hchart_cube.comp (biLipschitzWith_ofLp (n - 1)).biLipschitzOnWith
      (Set.mapsTo_image WithLp.ofLp (shiftedUnitCube m (n - 1)))
  have himg : (sphericalChart n ∘ WithLp.ofLp) '' shiftedUnitCube m (n - 1) =
      sphereEmbeddedUnitCube m n :=
    Set.image_comp (sphericalChart n) WithLp.ofLp (shiftedUnitCube m (n - 1))
  rw [← himg]
  exact (hcomp.isMinkowskiNonDegenerate_image_iff
    (mul_pos (by positivity) hK₁) (mul_pos hK₂ zero_lt_one)).mpr
    (isMinkowskiNonDegenerate_shiftedUnitCube (by omega : m ≤ n - 1))

/-- For `m < n`, the upper box-counting dimension of `sphereEmbeddedUnitCube m n` equals `m`. -/
theorem upperBoxDim_sphereEmbeddedUnitCube {m n : ℕ} (hmn : m < n) :
    Metric.upperBoxDim (sphereEmbeddedUnitCube m n) = (m : ℝ≥0∞) := by
  rw [(isMinkowskiNonDegenerate_sphereEmbeddedUnitCube hmn).upperBoxDim_eq, ENNReal.ofReal_natCast]

/-- For `m < n`, the lower box-counting dimension of `sphereEmbeddedUnitCube m n` equals `m`. -/
theorem lowerBoxDim_sphereEmbeddedUnitCube {m n : ℕ} (hmn : m < n) :
    Metric.lowerBoxDim (sphereEmbeddedUnitCube m n) = (m : ℝ≥0∞) := by
  rw [(isMinkowskiNonDegenerate_sphereEmbeddedUnitCube hmn).lowerBoxDim_eq, ENNReal.ofReal_natCast]

end SphericalCubeEmbedding

end Papers.arxiv_1802_00870
