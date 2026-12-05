module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meurig T. Gallagher, Debajyoti Choudhuri,
   David J. Smith, "Sharp quadrature error bounds for the nearest-neighbor discretization of the
   regularized stokeslet boundary integral equation", arXiv:1806.01560 (v1),
   https://arxiv.org/abs/1806.01560. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_01560.Defs

/-!
# Regularized Stokeslet Kernel Properties and Discretization Geometry

This module establishes the fundamental algebraic, asymptotic, and geometric properties of the
three-dimensional regularized stokeslet kernel and the nearest-neighbor discretization regimes:

1. **Symmetry, self-evaluation, and two-sided near-field bounds**: index and point symmetry of
   `regStokesletKernel`, exact self-evaluation `S_{ii}^\varepsilon(x, x) = 2 / \varepsilon` and
   `S_{ij}^\varepsilon(x, x) = 0` (`i \ne j`), and sharp two-sided bounds in terms of the
   near-singular radial kernel `(‖x - y‖^2 + \varepsilon^2)^{-1/2}`.
2. **Singular Oseen tensor limit and fundamental Stokeslet action**: explicit vector-form
   Stokeslet velocity action of `oseenTensor` and pointwise convergence
   `S_{ij}^\varepsilon(x, y) \to S_{ij}(x, y)` as `\varepsilon \to 0^+` for `x \ne y`.
3. **Discretization geometry, classification, and Nyström specialization**: equivalence between
   disjointness `ℱ \cap 𝒬 = \emptyset` and `\delta > 0`, vanishing of `\delta` for contained,
   general, and Nyström discretizations, trichotomy of discretization regimes, existence of binary
   nearest-neighbor projection matrices `\nu`, and exact reduction of `nearestNeighborVelocity` to
   `nystromVelocity` when `ℱ = 𝒬` and `\nu = I`.
4. **Non-vacuous three-dimensional witnesses**: concrete point families in `\mathbb{R}^3`
   realizing the disjoint, contained, and general regimes with strictly positive discretization
   finenesses and nearest-neighbor projections.

## Main declarations

- `Papers.arxiv_1806_01560.regStokesletKernel_symm_index`,
  `Papers.arxiv_1806_01560.regStokesletKernel_symm_points`,
  `Papers.arxiv_1806_01560.regStokesletKernel_self_diag`,
  `Papers.arxiv_1806_01560.regStokesletKernel_self_offDiag`,
  `Papers.arxiv_1806_01560.regStokesletKernel_diag_ge`,
  `Papers.arxiv_1806_01560.regStokesletKernel_diag_le`,
  `Papers.arxiv_1806_01560.abs_regStokesletKernel_offDiag_le`.
- `Papers.arxiv_1806_01560.oseenTensor_mulVec_eq`,
  `Papers.arxiv_1806_01560.tendsto_regStokesletKernel_zero`.
- `Papers.arxiv_1806_01560.isDisjointDiscretization_iff_minSetDist_pos`,
  `Papers.arxiv_1806_01560.minSetDist_eq_zero_iff_inter_nonempty`,
  `Papers.arxiv_1806_01560.IsContainedDiscretization.minSetDist_eq_zero`,
  `Papers.arxiv_1806_01560.IsGeneralDiscretization.minSetDist_eq_zero`,
  `Papers.arxiv_1806_01560.IsNystromDiscretization.minSetDist_eq_zero`,
  `Papers.arxiv_1806_01560.discretization_trichotomy`,
  `Papers.arxiv_1806_01560.exists_isNearestNeighborProj`,
  `Papers.arxiv_1806_01560.isNearestNeighborProj_one`,
  `Papers.arxiv_1806_01560.nearestNeighborVelocity_eq_nystromVelocity`.
- `Papers.arxiv_1806_01560.exists_disjoint_discretization_witness`,
  `Papers.arxiv_1806_01560.exists_contained_discretization_witness`,
  `Papers.arxiv_1806_01560.exists_general_discretization_witness`.

## Source correspondence

- `main_v4.tex` (`arXiv:1806.01560v1`), Section 1.1:
  - Equations (3)–(4) (lines 48–54): `regStokesletKernel_symm_index`,
    `regStokesletKernel_symm_points`, `oseenTensor_mulVec_eq`, `tendsto_regStokesletKernel_zero`.
  - Equations (5) and (7) (lines 59 and 71): `exists_isNearestNeighborProj`,
    `isNearestNeighborProj_one`, `nearestNeighborVelocity_eq_nystromVelocity`.
- `main_v4.tex` (`arXiv:1806.01560v1`), Section 2:
  - Line 81 (`S_{jk}^\varepsilon(x, x) \sim \varepsilon^{-1}`):
    `regStokesletKernel_self_diag`, `regStokesletKernel_self_offDiag`.
  - Equation (8) (line 83) and lines 96–101 (Figure 1):
    `isDisjointDiscretization_iff_minSetDist_pos`, `minSetDist_eq_zero_iff_inter_nonempty`,
    `IsContainedDiscretization.minSetDist_eq_zero`, `IsGeneralDiscretization.minSetDist_eq_zero`,
    `IsNystromDiscretization.minSetDist_eq_zero`, `discretization_trichotomy`, and the three
    witness theorems.
  - Line 112 (near-field behavior `(r^2 + \varepsilon^2)^{-1/2}`):
    `regStokesletKernel_diag_ge`, `regStokesletKernel_diag_le`,
    `abs_regStokesletKernel_offDiag_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1806_01560

/-! ### Symmetry, self-evaluation, and near-field bounds for `regStokesletKernel` -/

/-- Index symmetry `S_{ij}^\varepsilon(x, y) = S_{ji}^\varepsilon(x, y)` of the regularized
stokeslet kernel. -/
theorem regStokesletKernel_symm_index (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    regStokesletKernel ε x y i j = regStokesletKernel ε x y j i := by
  rw [regStokesletKernel_def, regStokesletKernel_def]
  simp only [eq_comm]
  ring

/-- Spatial point symmetry `S_{ij}^\varepsilon(x, y) = S_{ij}^\varepsilon(y, x)` of the
regularized stokeslet kernel. -/
theorem regStokesletKernel_symm_points (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    regStokesletKernel ε x y i j = regStokesletKernel ε y x i j := by
  rw [regStokesletKernel_def, regStokesletKernel_def, norm_sub_rev]
  ring

/-- Exact diagonal self-evaluation `S_{ii}^\varepsilon(x, x) = 2 \varepsilon^{-1}` for
`\varepsilon > 0`. -/
theorem regStokesletKernel_self_diag {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    regStokesletKernel ε x x i i = 2 * ε⁻¹ := by
  rw [regStokesletKernel_diag]
  have hsq : Real.sqrt (‖x - x‖ ^ 2 + ε ^ 2) = ε := by
    simp [Real.sqrt_sq hε.le]
  rw [hsq]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, add_zero]
  field_simp

/-- Exact off-diagonal self-evaluation `S_{ij}^\varepsilon(x, x) = 0` for `i \ne j`. -/
theorem regStokesletKernel_self_offDiag (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) {i j : Fin 3}
    (hij : i ≠ j) :
    regStokesletKernel ε x x i j = 0 := by
  rw [regStokesletKernel_offDiag _ _ _ hij]
  simp

private lemma sqrt_norm_sq_add_sq_pos {ε : ℝ} (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin 3)) :
    0 < Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))

private lemma sq_sqrt_norm_sq_add_sq (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    (Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2)) ^ 2 = ‖x - y‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma coord_diff_sq_le_norm_sq (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (x i - y i) ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have h1 : |x i - y i| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p := 2) (x - y) i)
  calc (x i - y i) ^ 2 = |x i - y i| ^ 2 := (sq_abs _).symm
    _ ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- Sharp lower bound `(‖x - y‖^2 + \varepsilon^2)^{-1/2} \le S_{ii}^\varepsilon(x, y)` on
diagonal entries of the regularized stokeslet kernel for `\varepsilon > 0`. -/
theorem regStokesletKernel_diag_ge {ε : ℝ} (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    (Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2))⁻¹ ≤ regStokesletKernel ε x y i i := by
  set s := Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2)
  have hs : 0 < s := sqrt_norm_sq_add_sq_pos hε x y
  have hs2 : s ^ 2 = ‖x - y‖ ^ 2 + ε ^ 2 := sq_sqrt_norm_sq_add_sq ε x y
  have hs_eq : s⁻¹ = s ^ 2 / s ^ 3 := by
    have : s ≠ 0 := hs.ne'
    field_simp
  rw [regStokesletKernel_diag, hs_eq]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hs.le 3)
  rw [hs2]
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hcoord : 0 ≤ (x i - y i) ^ 2 := sq_nonneg _
  linarith

/-- Sharp upper bound `S_{ii}^\varepsilon(x, y) \le 2 (‖x - y‖^2 + \varepsilon^2)^{-1/2}` on
diagonal entries of the regularized stokeslet kernel for `\varepsilon > 0`. -/
theorem regStokesletKernel_diag_le {ε : ℝ} (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    regStokesletKernel ε x y i i ≤ 2 * (Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2))⁻¹ := by
  set s := Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2)
  have hs : 0 < s := sqrt_norm_sq_add_sq_pos hε x y
  have hs2 : s ^ 2 = ‖x - y‖ ^ 2 + ε ^ 2 := sq_sqrt_norm_sq_add_sq ε x y
  have hs_eq : 2 * s⁻¹ = (2 * s ^ 2) / s ^ 3 := by
    have : s ≠ 0 := hs.ne'
    field_simp
  rw [regStokesletKernel_diag, hs_eq]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hs.le 3)
  rw [hs2]
  have hcoord := coord_diff_sq_le_norm_sq x y i
  linarith

/-- Sharp magnitude bound `|S_{ij}^\varepsilon(x, y)| \le (‖x - y‖^2 + \varepsilon^2)^{-1/2}`
on off-diagonal entries (`i \ne j`) of the regularized stokeslet kernel for `\varepsilon > 0`. -/
theorem abs_regStokesletKernel_offDiag_le {ε : ℝ} (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin 3))
    {i j : Fin 3} (hij : i ≠ j) :
    |regStokesletKernel ε x y i j| ≤ (Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2))⁻¹ := by
  set s := Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2)
  have hs : 0 < s := sqrt_norm_sq_add_sq_pos hε x y
  have hs2 : s ^ 2 = ‖x - y‖ ^ 2 + ε ^ 2 := sq_sqrt_norm_sq_add_sq ε x y
  have hs_eq : s⁻¹ = s ^ 2 / s ^ 3 := by
    have : s ≠ 0 := hs.ne'
    field_simp
  rw [regStokesletKernel_offDiag _ _ _ hij, abs_div, abs_of_pos (pow_pos hs 3), abs_mul, hs_eq]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hs.le 3)
  rw [hs2]
  have hi : |x i - y i| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p := 2) (x - y) i)
  have hj : |x j - y j| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p := 2) (x - y) j)
  calc |x i - y i| * |x j - y j| ≤ ‖x - y‖ * ‖x - y‖ :=
        mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
    _ = ‖x - y‖ ^ 2 := (sq _).symm
    _ ≤ ‖x - y‖ ^ 2 + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg ε)

/-! ### Singular Oseen tensor limit and fundamental Stokeslet action -/

/-- Matrix-vector action of the singular Oseen tensor `S_{jk}(x, y)` (Equation (4)) equals the
`j`-th velocity component of the classical three-dimensional fundamental Stokeslet
`(8π)⁻¹ (‖x - y‖⁻¹ F + ‖x - y‖⁻³ ⟨x - y, F⟩ (x - y))`. -/
theorem oseenTensor_mulVec_eq (x y F : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    (8 * Real.pi)⁻¹ * ∑ k : Fin 3, oseenTensor x y j k * F k =
      (8 * Real.pi)⁻¹ *
        (‖x - y‖⁻¹ * F j + ‖x - y‖ ^ (-3 : ℝ) * inner ℝ (x - y) F * (x j - y j)) := by
  congr 1
  have hsum :
      ∑ k : Fin 3, oseenTensor x y j k * F k =
        (∑ k : Fin 3, (if j = k then (1 : ℝ) else 0) / ‖x - y‖ * F k) +
          ∑ k : Fin 3, (x j - y j) * (x k - y k) / ‖x - y‖ ^ 3 * F k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [oseenTensor_def]
      ring
  have h1 :
      (∑ k : Fin 3, (if j = k then (1 : ℝ) else 0) / ‖x - y‖ * F k) =
        ‖x - y‖⁻¹ * F j := by
    have hrew :
        (fun k : Fin 3 ↦ (if j = k then (1 : ℝ) else 0) / ‖x - y‖ * F k) =
          fun k : Fin 3 ↦ if j = k then ‖x - y‖⁻¹ * F k else 0 := by
      funext k
      split_ifs <;> simp [one_div]
    rw [hrew, Finset.sum_ite_eq]
    simp
  have hinner : inner ℝ (x - y) F = ∑ k : Fin 3, (x k - y k) * F k := by
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hrpow : ‖x - y‖ ^ (-3 : ℝ) = (‖x - y‖ ^ (3 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg (x - y)), ← Real.rpow_natCast]
    norm_num
  have h2 :
      (∑ k : Fin 3, (x j - y j) * (x k - y k) / ‖x - y‖ ^ 3 * F k) =
        ‖x - y‖ ^ (-3 : ℝ) * inner ℝ (x - y) F * (x j - y j) := by
    rw [hinner, hrpow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, h1, h2]

/-- Pointwise convergence `S_{ij}^\varepsilon(x, y) \to S_{ij}(x, y)` as `\varepsilon \to 0^+`
for distinct points `x \ne y` (Equations (3)–(4)). -/
theorem tendsto_regStokesletKernel_zero {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y)
    (i j : Fin 3) :
    Filter.Tendsto (fun ε ↦ regStokesletKernel ε x y i j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (oseenTensor x y i j)) := by
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hcont : Continuous fun ε : ℝ ↦
      ((if i = j then (1 : ℝ) else 0) * (‖x - y‖ ^ 2 + 2 * ε ^ 2) + (x i - y i) * (x j - y j)) /
        (Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2)) ^ 3 := by
    refine Continuous.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro ε
      have hpos : 0 < ‖x - y‖ ^ 2 + ε ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos hr_pos) (sq_nonneg ε)
      exact pow_ne_zero 3 (Real.sqrt_pos.mpr hpos).ne'
  have hval :
      ((if i = j then (1 : ℝ) else 0) * (‖x - y‖ ^ 2 + 2 * (0 : ℝ) ^ 2) +
          (x i - y i) * (x j - y j)) /
        (Real.sqrt (‖x - y‖ ^ 2 + (0 : ℝ) ^ 2)) ^ 3 = oseenTensor x y i j := by
    rw [oseenTensor_def]
    have hsqrt0 : Real.sqrt (‖x - y‖ ^ 2 + (0 : ℝ) ^ 2) = ‖x - y‖ := by
      simp [Real.sqrt_sq hr_pos.le]
    rw [hsqrt0]
    field_simp
    ring
  rw [funext (fun ε ↦ regStokesletKernel_def ε x y i j), ← hval]
  exact hcont.tendsto 0

/-! ### Discretization geometry, regime classification, and Nyström specialization -/

private lemma isDisjointDiscretization_iff_disjoint {N Q : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (X : Fin Q → EuclideanSpace ℝ (Fin 3)) :
    IsDisjointDiscretization x X ↔ Disjoint (Set.range x) (Set.range X) := by
  rw [isDisjointDiscretization_iff, Set.disjoint_left]
  constructor
  · rintro h _ ⟨n, rfl⟩ ⟨q, hq⟩
    exact h n q hq.symm
  · intro h n q hnq
    exact h ⟨n, rfl⟩ ⟨q, hnq.symm⟩

private lemma isContainedDiscretization_iff_subset {N Q : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (X : Fin Q → EuclideanSpace ℝ (Fin 3)) :
    IsContainedDiscretization x X ↔ Set.range x ⊆ Set.range X := by
  rw [isContainedDiscretization_iff, Set.range_subset_iff]
  simp only [Set.mem_range]

/-- The force and quadrature point families are disjoint (`ℱ \cap 𝒬 = \emptyset`) if and only if
their minimum separation distance `\delta` is strictly positive. -/
theorem isDisjointDiscretization_iff_minSetDist_pos {N Q : ℕ} [NeZero N] [NeZero Q]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (X : Fin Q → EuclideanSpace ℝ (Fin 3)) :
    IsDisjointDiscretization x X ↔ 0 < minSetDist x X := by
  rw [isDisjointDiscretization_iff, minSetDist_def, Finset.lt_inf'_iff]
  constructor
  · intro h p _
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (h p.1 p.2))
  · intro h n q
    exact sub_ne_zero.mp (norm_pos_iff.mp (h (n, q) (Finset.mem_univ _)))

/-- The minimum separation distance `\delta` equals `0` if and only if the force and quadrature
point sets intersect (`ℱ \cap 𝒬 \ne \emptyset`). -/
theorem minSetDist_eq_zero_iff_inter_nonempty {N Q : ℕ} [NeZero N] [NeZero Q]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (X : Fin Q → EuclideanSpace ℝ (Fin 3)) :
    minSetDist x X = 0 ↔ (Set.range x ∩ Set.range X).Nonempty := by
  have hnonneg : 0 ≤ minSetDist x X := minSetDist_nonneg x X
  rw [← Set.not_disjoint_iff_nonempty_inter, ← isDisjointDiscretization_iff_disjoint,
    isDisjointDiscretization_iff_minSetDist_pos]
  constructor
  · intro h0 hpos
    linarith
  · intro hnot
    linarith

/-- Any contained discretization (`ℱ \subseteq 𝒬`, `N \ge 1`) has zero minimum separation
distance (`\delta = 0`). -/
theorem IsContainedDiscretization.minSetDist_eq_zero {N Q : ℕ} [NeZero N] [NeZero Q]
    {x : Fin N → EuclideanSpace ℝ (Fin 3)} {X : Fin Q → EuclideanSpace ℝ (Fin 3)}
    (h : IsContainedDiscretization x X) :
    minSetDist x X = 0 := by
  rw [minSetDist_eq_zero_iff_inter_nonempty]
  let n₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  obtain ⟨q₀, hq₀⟩ := (isContainedDiscretization_iff x X).mp h n₀
  exact ⟨x n₀, ⟨n₀, rfl⟩, ⟨q₀, hq₀⟩⟩

/-- Any general partially overlapping discretization (`ℱ \cap 𝒬 \ne \emptyset` and
`ℱ \not\subseteq 𝒬`) has zero minimum separation distance (`\delta = 0`). -/
theorem IsGeneralDiscretization.minSetDist_eq_zero {N Q : ℕ} [NeZero N] [NeZero Q]
    {x : Fin N → EuclideanSpace ℝ (Fin 3)} {X : Fin Q → EuclideanSpace ℝ (Fin 3)}
    (h : IsGeneralDiscretization x X) :
    minSetDist x X = 0 :=
  (minSetDist_eq_zero_iff_inter_nonempty x X).mpr ((isGeneralDiscretization_def x X).mp h).1

/-- Any classic Nyström coincidence discretization (`ℱ = 𝒬`) is contained (`ℱ \subseteq 𝒬`). -/
theorem IsNystromDiscretization.isContainedDiscretization {N Q : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin 3)} {X : Fin Q → EuclideanSpace ℝ (Fin 3)}
    (h : IsNystromDiscretization x X) :
    IsContainedDiscretization x X := by
  rw [isContainedDiscretization_iff_subset, ← (isNystromDiscretization_def x X).mp h]

/-- Any classic Nyström coincidence discretization (`ℱ = 𝒬`, `N, Q \ge 1`) has zero minimum
separation distance (`\delta = 0`). -/
theorem IsNystromDiscretization.minSetDist_eq_zero {N Q : ℕ} [NeZero N] [NeZero Q]
    {x : Fin N → EuclideanSpace ℝ (Fin 3)} {X : Fin Q → EuclideanSpace ℝ (Fin 3)}
    (h : IsNystromDiscretization x X) :
    minSetDist x X = 0 :=
  h.isContainedDiscretization.minSetDist_eq_zero

/-- Exhaustive trichotomy of discretization regimes: every pair `(x, X)` is disjoint, contained,
or general. -/
theorem discretization_trichotomy {N Q : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (X : Fin Q → EuclideanSpace ℝ (Fin 3)) :
    IsDisjointDiscretization x X ∨ IsContainedDiscretization x X ∨
      IsGeneralDiscretization x X := by
  classical
  by_cases hdisj : Disjoint (Set.range x) (Set.range X)
  · exact Or.inl ((isDisjointDiscretization_iff_disjoint x X).mpr hdisj)
  · by_cases hsub : Set.range x ⊆ Set.range X
    · exact Or.inr (Or.inl ((isContainedDiscretization_iff_subset x X).mpr hsub))
    · refine Or.inr (Or.inr ?_)
      rw [isGeneralDiscretization_def]
      exact ⟨Set.not_disjoint_iff_nonempty_inter.mp hdisj, hsub⟩

/-- Existence of a valid binary nearest-neighbor projection matrix `\nu` from quadrature points `X`
to any non-empty force point family `x` (`N \ge 1`). -/
theorem exists_isNearestNeighborProj {N Q : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (X : Fin Q → EuclideanSpace ℝ (Fin 3)) :
    ∃ ν : Matrix (Fin Q) (Fin N) ℝ, IsNearestNeighborProj x X ν := by
  classical
  have hmin_ex : ∀ q : Fin Q, ∃ n : Fin N, ∀ m : Fin N, ‖X q - x n‖ ≤ ‖X q - x m‖ := by
    intro q
    obtain ⟨n, _, hn⟩ :=
      Finset.exists_min_image Finset.univ (fun n : Fin N ↦ ‖X q - x n‖) Finset.univ_nonempty
    exact ⟨n, fun m ↦ hn m (Finset.mem_univ m)⟩
  let idx : Fin Q → Fin N := fun q ↦ Classical.choose (hmin_ex q)
  have hidx : ∀ q : Fin Q, ∀ m : Fin N, ‖X q - x (idx q)‖ ≤ ‖X q - x m‖ :=
    fun q ↦ Classical.choose_spec (hmin_ex q)
  refine ⟨Matrix.of fun q n ↦ if n = idx q then 1 else 0, ?_⟩
  rw [isNearestNeighborProj_def]
  refine ⟨?_, ?_, ?_⟩
  · intro q n
    simp only [Matrix.of_apply]
    split_ifs <;> simp
  · intro q
    simp [Matrix.of_apply]
  · intro q n hqn m
    simp only [Matrix.of_apply] at hqn
    have hnq : n = idx q := by
      by_contra hne
      simp [hne] at hqn
    subst hnq
    exact hidx q m

/-- The identity matrix is a valid nearest-neighbor projection when the force and quadrature
point families coincide (`x = X`). -/
theorem isNearestNeighborProj_one {Q : ℕ} (X : Fin Q → EuclideanSpace ℝ (Fin 3)) :
    IsNearestNeighborProj X X (1 : Matrix (Fin Q) (Fin Q) ℝ) := by
  rw [isNearestNeighborProj_def]
  refine ⟨?_, ?_, ?_⟩
  · intro q n
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  · intro q
    simp [Matrix.one_apply]
  · intro q n hqn m
    simp only [Matrix.one_apply] at hqn
    have hqn_eq : q = n := by
      by_contra hne
      simp [hne] at hqn
    subst hqn_eq
    simp

/-- When the force and quadrature points coincide (`x = X`) and `\nu = I`, the nearest-neighbor
regularized stokeslet velocity reduces identically to the classic Nyström velocity. -/
theorem nearestNeighborVelocity_eq_nystromVelocity (ε : ℝ) {Q : ℕ}
    (X F : Fin Q → EuclideanSpace ℝ (Fin 3)) (m : Fin Q) (j : Fin 3) :
    nearestNeighborVelocity ε X X (1 : Matrix (Fin Q) (Fin Q) ℝ) F m j =
      nystromVelocity ε X F m j := by
  rw [nearestNeighborVelocity_def, nystromVelocity_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hrow :
      (∑ q : Fin Q,
        regStokesletKernel ε (X m) (X q) j k * (1 : Matrix (Fin Q) (Fin Q) ℝ) q n) =
      regStokesletKernel ε (X m) (X n) j k := by
    have hrew :
        (fun q : Fin Q ↦
          regStokesletKernel ε (X m) (X q) j k * (1 : Matrix (Fin Q) (Fin Q) ℝ) q n) =
        fun q : Fin Q ↦ if q = n then regStokesletKernel ε (X m) (X q) j k else 0 := by
      funext q
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    rw [hrew, Finset.sum_ite_eq']
    simp
  rw [hrow]

/-! ### Non-vacuous three-dimensional witnesses for the discretization regimes -/

private def pt3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private lemma pt3_apply_zero (a b c : ℝ) : pt3 a b c 0 = a := rfl

private lemma pointSetFineness_pos_of_injective {M : ℕ} (hM : 2 ≤ M)
    {pts : Fin M → EuclideanSpace ℝ (Fin 3)} (hinj : Function.Injective pts) :
    0 < pointSetFineness hM pts := by
  rw [pointSetFineness_def]
  have hm0 : (⟨0, by omega⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
  refine lt_of_lt_of_le ?_ (Finset.le_sup' _ hm0)
  rw [Finset.lt_inf'_iff]
  intro n hn
  have hne : (⟨0, by omega⟩ : Fin M) ≠ n := (Finset.ne_of_mem_erase hn).symm
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hne))

private lemma injective_of_apply_zero {M : ℕ} {pts : Fin M → EuclideanSpace ℝ (Fin 3)}
    (h : Function.Injective (fun i ↦ pts i 0)) : Function.Injective pts :=
  fun _ _ hab ↦ h (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hab)

private lemma injective_pt3_pair {a₀ a₁ : ℝ} (hne : a₀ ≠ a₁) :
    Function.Injective ![pt3 a₀ 1 0, pt3 a₁ 1 0] := by
  refine injective_of_apply_zero fun a b hab ↦ ?_
  fin_cases a <;> fin_cases b <;> simp_all [pt3_apply_zero]

private lemma injective_pt3_triple {a₀ a₁ a₂ : ℝ} (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂) :
    Function.Injective ![pt3 a₀ 1 0, pt3 a₁ 1 0, pt3 a₂ 1 0] := by
  refine injective_of_apply_zero fun a b hab ↦ ?_
  fin_cases a <;> fin_cases b <;> simp_all [pt3_apply_zero]

/-- Non-vacuous three-dimensional witness for the disjoint discretization regime
(`ℱ \cap 𝒬 = \emptyset`, `\delta > 0`) with `N = 2` force points, `Q = 3` quadrature points,
strictly positive finenesses `h_f > 0` and `h_q > 0`, and a nearest-neighbor projection `\nu`. -/
theorem exists_disjoint_discretization_witness :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) (X : Fin 3 → EuclideanSpace ℝ (Fin 3))
      (ν : Matrix (Fin 3) (Fin 2) ℝ),
      IsDisjointDiscretization x X ∧
      0 < minSetDist x X ∧
      0 < pointSetFineness (by omega : 2 ≤ 2) x ∧
      0 < pointSetFineness (by omega : 2 ≤ 3) X ∧
      IsNearestNeighborProj x X ν := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![pt3 0 1 0, pt3 2 1 0]
  let X : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![pt3 1 1 0, pt3 3 1 0, pt3 4 1 0]
  have hdisj : IsDisjointDiscretization x X := by
    rw [isDisjointDiscretization_iff]
    intro n q hnq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hnq
    fin_cases n <;> fin_cases q <;> norm_num [x, X, pt3_apply_zero] at h0
  obtain ⟨ν, hν⟩ := exists_isNearestNeighborProj x X
  exact ⟨x, X, ν, hdisj, (isDisjointDiscretization_iff_minSetDist_pos x X).mp hdisj,
    pointSetFineness_pos_of_injective _ (injective_pt3_pair (by norm_num)),
    pointSetFineness_pos_of_injective _
      (injective_pt3_triple (by norm_num) (by norm_num) (by norm_num)), hν⟩

/-- Non-vacuous three-dimensional witness for the contained discretization regime
(`ℱ \subseteq 𝒬`, `\delta = 0`) with `N = 2` force points, `Q = 3` quadrature points,
strictly positive finenesses `h_f > 0` and `h_q > 0`, and a nearest-neighbor projection `\nu`. -/
theorem exists_contained_discretization_witness :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) (X : Fin 3 → EuclideanSpace ℝ (Fin 3))
      (ν : Matrix (Fin 3) (Fin 2) ℝ),
      IsContainedDiscretization x X ∧
      minSetDist x X = 0 ∧
      0 < pointSetFineness (by omega : 2 ≤ 2) x ∧
      0 < pointSetFineness (by omega : 2 ≤ 3) X ∧
      IsNearestNeighborProj x X ν := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![pt3 0 1 0, pt3 2 1 0]
  let X : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![pt3 0 1 0, pt3 1 1 0, pt3 2 1 0]
  have hcont : IsContainedDiscretization x X := by
    rw [isContainedDiscretization_iff]
    intro n
    fin_cases n
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨ν, hν⟩ := exists_isNearestNeighborProj x X
  exact ⟨x, X, ν, hcont, hcont.minSetDist_eq_zero,
    pointSetFineness_pos_of_injective _ (injective_pt3_pair (by norm_num)),
    pointSetFineness_pos_of_injective _
      (injective_pt3_triple (by norm_num) (by norm_num) (by norm_num)), hν⟩

/-- Non-vacuous three-dimensional witness for the general partially overlapping discretization
regime (`ℱ \cap 𝒬 \ne \emptyset`, `ℱ \not\subseteq 𝒬`, `\delta = 0`) with `N = 2` force points,
`Q = 3` quadrature points, strictly positive finenesses `h_f > 0` and `h_q > 0`, and a
nearest-neighbor projection `\nu`. -/
theorem exists_general_discretization_witness :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) (X : Fin 3 → EuclideanSpace ℝ (Fin 3))
      (ν : Matrix (Fin 3) (Fin 2) ℝ),
      IsGeneralDiscretization x X ∧
      minSetDist x X = 0 ∧
      0 < pointSetFineness (by omega : 2 ≤ 2) x ∧
      0 < pointSetFineness (by omega : 2 ≤ 3) X ∧
      IsNearestNeighborProj x X ν := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![pt3 0 1 0, pt3 2 1 0]
  let X : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![pt3 0 1 0, pt3 1 1 0, pt3 3 1 0]
  have hgen : IsGeneralDiscretization x X := by
    rw [isGeneralDiscretization_def]
    refine ⟨⟨x 0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩, ?_⟩
    intro hsub
    obtain ⟨q, hq⟩ := hsub ⟨1, rfl⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hq
    fin_cases q <;> norm_num [x, X, pt3_apply_zero] at h0
  obtain ⟨ν, hν⟩ := exists_isNearestNeighborProj x X
  exact ⟨x, X, ν, hgen, hgen.minSetDist_eq_zero,
    pointSetFineness_pos_of_injective _ (injective_pt3_pair (by norm_num)),
    pointSetFineness_pos_of_injective _
      (injective_pt3_triple (by norm_num) (by norm_num) (by norm_num)), hν⟩

end Papers.arxiv_1806_01560
