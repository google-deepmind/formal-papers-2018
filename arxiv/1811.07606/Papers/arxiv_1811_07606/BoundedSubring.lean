module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Deb Ray, Atanu Mondal, "On Rings of
   Baire one functions", arXiv:1811.07606, https://arxiv.org/abs/1811.07606, DOI:
   https://doi.org/10.4995/agt.2019.10776. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.IntermediateRing
public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Instances.Rat
public import Papers.arxiv_1811_07606.BaireOneRing

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.RatLemmas

/-!
# Properness of $B_1^*(X)$ in $B_1(X)$ and Ring Homomorphisms

This module formalizes Section 3 ("Is $B_1^*(X)$ always a proper subring of $B_1(X)$?") of
A. Deb Ray and Atanu Mondal, *On Rings of Baire one functions* (`arXiv:1811.07606`), in Lean with
standard axioms.

Unlike the continuous setting—where $C^*(X) = C(X)$ characterizes pseudocompact spaces and holds
on every compact space—the bounded Baire class one subring $B_1^*(X)$ is a proper subring of
$B_1(X)$ whenever a `[0, 1]`-valued continuous function has `0` as a limit point of its range, or
more generally whenever any `f : C(X, ℝ)` has any real accumulation point in `Set.range f`. In
particular, on the compact unit interval `[0, 1]`, $C^*([0, 1]) = C([0, 1])$ while
$B_1^*([0, 1]) \subsetneq B_1([0, 1])$. We derive the topological consequences of the equality
$B_1^*(X) = B_1(X)$ (absence of range accumulation points, disconnectedness in the presence of a
nonconstant continuous function, pseudocompactness, and total disconnectedness on functionally
Hausdorff spaces, together with the failure of the converse on `ℚ`), and establish the automatic
order/lattice preservation and bounded-element preservation of all ring homomorphisms from $B_1(Y)$
or $B_1^*(Y)$ into $B_1(X)$.

## Main declarations

- `Papers.arxiv_1811_07606.BaireOneMap.piecewiseReciprocalApprox`,
  `Papers.arxiv_1811_07606.BaireOneMap.piecewiseReciprocal`,
  `Papers.arxiv_1811_07606.BaireOneMap.piecewiseReciprocal_notMem_boundedSubring`:
  the continuous approximants $g_n$ and unbounded piecewise reciprocal Baire class one function $g$
  associated with `f : C(X, ℝ)` valued in `[0, 1]` whose range accumulates at `0`.
- `Papers.arxiv_1811_07606.exists_not_mem_boundedSubring_of_accPt_zero`,
  `Papers.arxiv_1811_07606.boundedSubring_lt_top_of_accPt_zero`,
  `Papers.arxiv_1811_07606.boundedSubring_ne_top_of_accPt_zero`,
  `Papers.arxiv_1811_07606.continuousMap_boundedSubring_Icc_zero_one_eq_top`,
  `Papers.arxiv_1811_07606.boundedSubring_Icc_zero_one_lt_top`,
  `Papers.arxiv_1811_07606.boundedSubring_Icc_zero_one_ne_top`:
  existence of unbounded Baire one functions when `0` is an accumulation point of `Set.range f`,
  and the contrast between $C^*([0, 1]) = C([0, 1])$ and $B_1^*([0, 1]) \subsetneq B_1([0, 1])$.
- `Papers.arxiv_1811_07606.not_accPt_zero_range_of_boundedSubring_eq_top`,
  `Papers.arxiv_1811_07606.not_accPt_range_of_boundedSubring_eq_top`,
  `Papers.arxiv_1811_07606.not_preconnectedSpace_of_boundedSubring_eq_top`,
  `Papers.arxiv_1811_07606.not_connectedSpace_of_boundedSubring_eq_top`,
  `Papers.arxiv_1811_07606.isPseudocompact_of_boundedSubring_eq_top`,
  `Papers.arxiv_1811_07606.continuousMap_boundedSubring_eq_top_of_boundedSubring_eq_top`:
  absence of range accumulation points, failure of connectedness, and pseudocompactness when
  $B_1^*(X) = B_1(X)$.
- `Papers.arxiv_1811_07606.isFunctionallyHausdorff_iff_forall_ne_exists_continuous_zero_one`,
  `Papers.arxiv_1811_07606`
  `.totallyDisconnectedSpace_of_isFunctionallyHausdorff_of_boundedSubring_eq_top`,
  `Papers.arxiv_1811_07606.isFunctionallyHausdorff_rat`,
  `Papers.arxiv_1811_07606.boundedSubring_rat_ne_top`,
  `Papers.arxiv_1811_07606`
  `.exists_isFunctionallyHausdorff_totallyDisconnected_boundedSubring_ne_top`:
  complete separation of points in functionally Hausdorff spaces, total disconnectedness when
  $B_1^*(X) = B_1(X)$, and the counterexample `ℚ` to the converse.
- `Papers.arxiv_1811_07606.ringHom_monotone`, `Papers.arxiv_1811_07606.ringHom_map_abs`,
  `Papers.arxiv_1811_07606.ringHom_map_sup`, `Papers.arxiv_1811_07606.ringHom_map_inf`,
  `Papers.arxiv_1811_07606.ringHomToLatticeHom`,
  `Papers.arxiv_1811_07606.boundedRingHom_monotone`,
  `Papers.arxiv_1811_07606.boundedRingHom_map_abs`,
  `Papers.arxiv_1811_07606.boundedRingHom_map_sup`,
  `Papers.arxiv_1811_07606.boundedRingHom_map_inf`,
  `Papers.arxiv_1811_07606.boundedRingHomToLatticeHom`:
  every ring homomorphism from $B_1(Y)$ or $B_1^*(Y)$ to $B_1(X)$ is a lattice homomorphism.
- `Papers.arxiv_1811_07606.ringHom_maps_boundedSubring`,
  `Papers.arxiv_1811_07606.boundedRingHom_mem_boundedSubring`,
  `Papers.arxiv_1811_07606.not_exists_surjective_boundedRingHom_of_not_totallyDisconnectedSpace`,
  `Papers.arxiv_1811_07606.nonempty_ringEquiv_boundedSubring_iff`,
  `Papers.arxiv_1811_07606.nonempty_boundedSubring_ringEquiv_iff`,
  `Papers.arxiv_1811_07606.map_boundedSubring_eq_of_boundedSubring_le_range`:
  preservation of bounded functions under ring homomorphisms, non-surjectivity onto $B_1(X)$ for
  non-totally-disconnected functionally Hausdorff spaces, ring isomorphism iff equality for
  $B_1^*(X) \le B_1(X)$, and surjectivity on bounded subrings when $B_1^*(X) \subseteq t(B_1(Y))$.

## Source correspondence

- `main.tex`, Section 3 ("Is $B_1^*(X)$ always a proper subring of
  $B_1(X)$?", lines 128–177):
  - Lines 129–130 (introductory comparison with $C^*(X)$ on compact spaces):
    `continuousMap_boundedSubring_Icc_zero_one_eq_top`, `boundedSubring_Icc_zero_one_lt_top`,
    `boundedSubring_Icc_zero_one_ne_top`.
  - Lines 130–145 (Theorem 3.1, ):
    `BaireOneMap.piecewiseReciprocalApprox`, `BaireOneMap.piecewiseReciprocal`,
    `BaireOneMap.piecewiseReciprocal_notMem_boundedSubring`,
    `exists_not_mem_boundedSubring_of_accPt_zero`, `boundedSubring_lt_top_of_accPt_zero`,
    `boundedSubring_ne_top_of_accPt_zero`.
  - Lines 146–148 (Remark 3.2, ):
    `not_accPt_zero_range_of_boundedSubring_eq_top`, `not_accPt_range_of_boundedSubring_eq_top`.
  - Lines 149–151 (Remark 3.3):
    `not_preconnectedSpace_of_boundedSubring_eq_top`,
    `not_connectedSpace_of_boundedSubring_eq_top`,
    `isPseudocompact_of_boundedSubring_eq_top`,
    `continuousMap_boundedSubring_eq_top_of_boundedSubring_eq_top`.
  - Lines 153–158 (Theorem 3.4, ):
    `isFunctionallyHausdorff_iff_forall_ne_exists_continuous_zero_one`,
    `totallyDisconnectedSpace_of_isFunctionallyHausdorff_of_boundedSubring_eq_top`.
  - Lines 159–161 (Remark 3.5):
    `isFunctionallyHausdorff_rat`, `continuousMap_boundedSubring_rat_ne_top`,
    `boundedSubring_rat_lt_top`, `boundedSubring_rat_ne_top`,
    `exists_isFunctionallyHausdorff_totallyDisconnected_boundedSubring_ne_top`.
  - Lines 163–165 (Theorem 3.6, ):
    `ringHom_monotone`, `ringHom_map_abs`, `ringHom_map_sup`, `ringHom_map_inf`,
    `ringHomToLatticeHom`, `boundedRingHom_monotone`, `boundedRingHom_map_abs`,
    `boundedRingHom_map_sup`, `boundedRingHom_map_inf`, `boundedRingHomToLatticeHom`.
  - Lines 166–168 (Theorem 3.7, ):
    `ringHom_maps_boundedSubring`, `map_boundedSubring_le`, `boundedRingHom_mem_boundedSubring`,
    `boundedRingHom_range_le_boundedSubring`.
  - Lines 169–171 (Corollary 3.8):
    `not_surjective_boundedRingHom_of_not_totallyDisconnectedSpace`,
    `not_exists_surjective_boundedRingHom_of_not_totallyDisconnectedSpace`.
  - Lines 172–174 (Corollary 3.9):
    `ringEquivBoundedSubringOfEqTop`, `nonempty_ringEquiv_boundedSubring_iff`,
    `nonempty_boundedSubring_ringEquiv_iff`.
  - Lines 175–177 (Theorem 3.10):
    `exists_mem_boundedSubring_map_eq_of_boundedSubring_le_range`,
    `map_boundedSubring_eq_of_boundedSubring_le_range`, `restrictBoundedSubring`,
    `surjective_restrictBoundedSubring_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology

namespace Papers.arxiv_1811_07606

/-! ### Unbounded Piecewise Reciprocal Construction and Properness of $B_1^*(X)$ -/

namespace BaireOneMap

section PiecewiseReciprocal

variable {X : Type*} [TopologicalSpace X]

/-- The `n`-th continuous approximant `x ↦ min (((n + 1) ^ 2) * f x) ((max (f x) (n + 1)⁻¹)⁻¹)`
to the piecewise reciprocal of `f : C(X, ℝ)`. On `{x | 0 ≤ f x ≤ (n + 1)⁻¹}` this equals
`((n + 1) ^ 2) * f x`, and on `{x | (n + 1)⁻¹ ≤ f x}` it equals `(f x)⁻¹`. -/
noncomputable def piecewiseReciprocalApprox (f : C(X, ℝ)) (n : ℕ) : C(X, ℝ) where
  toFun x := min (((n : ℝ) + 1) ^ 2 * f x) ((max (f x) (((n : ℝ) + 1)⁻¹))⁻¹)
  continuous_toFun := by
    refine (continuous_const.mul f.continuous).min ((f.continuous.max continuous_const).inv₀ ?_)
    intro x
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    exact (hpos.trans_le (le_max_right (f x) (((n : ℝ) + 1)⁻¹))).ne'

/-- Unfolds `BaireOneMap.piecewiseReciprocalApprox` on the underlying function. -/
theorem piecewiseReciprocalApprox_def (f : C(X, ℝ)) (n : ℕ) :
    ⇑(piecewiseReciprocalApprox f n) =
      fun x ↦ min (((n : ℝ) + 1) ^ 2 * f x) ((max (f x) (((n : ℝ) + 1)⁻¹))⁻¹) :=
  rfl

@[simp, grind =]
theorem piecewiseReciprocalApprox_apply (f : C(X, ℝ)) (n : ℕ) (x : X) :
    piecewiseReciprocalApprox f n x =
      min (((n : ℝ) + 1) ^ 2 * f x) ((max (f x) (((n : ℝ) + 1)⁻¹))⁻¹) :=
  rfl

/-- On `{x | f x ≤ (n + 1)⁻¹}`, `piecewiseReciprocalApprox f n x` agrees with the linear branch
`((n + 1) ^ 2) * f x`. -/
theorem piecewiseReciprocalApprox_of_le_inv (f : C(X, ℝ)) (n : ℕ) {x : X}
    (hx : f x ≤ ((n : ℝ) + 1)⁻¹) :
    piecewiseReciprocalApprox f n x = ((n : ℝ) + 1) ^ 2 * f x := by
  set m : ℝ := (n : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  rw [piecewiseReciprocalApprox_apply]
  change min (m ^ 2 * f x) ((max (f x) m⁻¹)⁻¹) = m ^ 2 * f x
  rw [max_eq_right hx, inv_inv]
  refine min_eq_left ?_
  calc m ^ 2 * f x ≤ m ^ 2 * m⁻¹ := mul_le_mul_of_nonneg_left hx (sq_nonneg m)
    _ = m := by field_simp [hm_pos.ne']

/-- On `{x | (n + 1)⁻¹ ≤ f x}`, `piecewiseReciprocalApprox f n x` agrees with the reciprocal branch
`(f x)⁻¹`. -/
theorem piecewiseReciprocalApprox_of_inv_le (f : C(X, ℝ)) (n : ℕ) {x : X}
    (hx : ((n : ℝ) + 1)⁻¹ ≤ f x) :
    piecewiseReciprocalApprox f n x = (f x)⁻¹ := by
  set m : ℝ := (n : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  have hfx_pos : 0 < f x := (inv_pos.mpr hm_pos).trans_le hx
  rw [piecewiseReciprocalApprox_apply]
  change min (m ^ 2 * f x) ((max (f x) m⁻¹)⁻¹) = (f x)⁻¹
  rw [max_eq_left hx]
  refine min_eq_right ?_
  have hmf : 1 ≤ m * f x := by
    calc (1 : ℝ) = m * m⁻¹ := (mul_inv_cancel₀ hm_pos.ne').symm
      _ ≤ m * f x := mul_le_mul_of_nonneg_left hx hm_pos.le
  have hsq : 1 ≤ (m * f x) ^ 2 := by nlinarith
  exact (inv_le_iff_one_le_mul₀' hfx_pos).mpr (by linear_combination hsq)

/-- For any nonnegative continuous function `f : C(X, ℝ)`, the continuous sequence
`piecewiseReciprocalApprox f` converges pointwise to `fun x ↦ if f x = 0 then 0 else (f x)⁻¹`. -/
theorem tendsto_piecewiseReciprocalApprox (f : C(X, ℝ)) (hf : ∀ x : X, 0 ≤ f x) (x : X) :
    Tendsto (fun n ↦ piecewiseReciprocalApprox f n x) atTop
      (𝓝 (if f x = 0 then (0 : ℝ) else (f x)⁻¹)) := by
  by_cases hfx : f x = 0
  · simp only [hfx, ↓reduceIte]
    have heq : (fun n ↦ piecewiseReciprocalApprox f n x) = fun _ ↦ (0 : ℝ) := by
      ext n
      have hle : f x ≤ ((n : ℝ) + 1)⁻¹ := by rw [hfx]; positivity
      rw [piecewiseReciprocalApprox_of_le_inv f n hle, hfx, mul_zero]
    rw [heq]
    exact tendsto_const_nhds
  · simp only [hfx, ↓reduceIte]
    have hfx_pos : 0 < f x := (hf x).lt_of_ne' hfx
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hfx_pos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ f x := by
      have hanti : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact hanti.trans (by simpa only [one_div] using hN.le)
    exact (piecewiseReciprocalApprox_of_inv_le f n hinv_le).symm

/-- The piecewise reciprocal Baire class one function associated with a `[0, 1]`-valued continuous
function `f : C(X, ℝ)`, taking the value `0` on `Z(f)` and `(f x)⁻¹` outside `Z(f)`. -/
noncomputable def piecewiseReciprocal (f : C(X, ℝ)) (hf : ∀ x : X, 0 ≤ f x ∧ f x ≤ 1) :
    BaireOneMap X :=
  ofTendstoContinuous (piecewiseReciprocalApprox f)
    (fun x ↦ if f x = 0 then 0 else (f x)⁻¹)
    (tendsto_piecewiseReciprocalApprox f fun x ↦ (hf x).1)

/-- Unfolds `BaireOneMap.piecewiseReciprocal` on the underlying function. -/
theorem piecewiseReciprocal_def (f : C(X, ℝ)) (hf : ∀ x : X, 0 ≤ f x ∧ f x ≤ 1) :
    ⇑(piecewiseReciprocal f hf) = fun x ↦ if f x = 0 then 0 else (f x)⁻¹ :=
  rfl

@[simp, grind =]
theorem piecewiseReciprocal_apply (f : C(X, ℝ)) (hf : ∀ x : X, 0 ≤ f x ∧ f x ≤ 1) (x : X) :
    piecewiseReciprocal f hf x = if f x = 0 then 0 else (f x)⁻¹ :=
  rfl

/-- `piecewiseReciprocal f hf` vanishes on the zero set `{x | f x = 0}`. -/
theorem piecewiseReciprocal_apply_of_eq_zero (f : C(X, ℝ)) (hf : ∀ x : X, 0 ≤ f x ∧ f x ≤ 1)
    {x : X} (hx : f x = 0) : piecewiseReciprocal f hf x = 0 := by
  simp [hx]

/-- Outside the zero set `{x | f x = 0}`, `piecewiseReciprocal f hf x` equals `(f x)⁻¹`. -/
theorem piecewiseReciprocal_apply_of_ne_zero (f : C(X, ℝ)) (hf : ∀ x : X, 0 ≤ f x ∧ f x ≤ 1)
    {x : X} (hx : f x ≠ 0) : piecewiseReciprocal f hf x = (f x)⁻¹ := by
  simp [hx]

/-- When `0` is an accumulation point of `Set.range f` for a `[0, 1]`-valued continuous function
`f : C(X, ℝ)`, `piecewiseReciprocal f hf` is unbounded on `X` (`∉ boundedSubring X`). -/
theorem piecewiseReciprocal_notMem_boundedSubring (f : C(X, ℝ))
    (hf : ∀ x : X, 0 ≤ f x ∧ f x ≤ 1) (hacc : AccPt (0 : ℝ) (𝓟 (Set.range f))) :
    piecewiseReciprocal f hf ∉ boundedSubring X := by
  rintro ⟨M, hM⟩
  set B : ℝ := max M 1
  have hB1_pos : 0 < B + 1 := by
    have : (1 : ℝ) ≤ B := le_max_right M 1
    linarith
  have hball : Metric.ball (0 : ℝ) (B + 1)⁻¹ ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (inv_pos.mpr hB1_pos)
  obtain ⟨y, ⟨hy_ball, ⟨x, rfl⟩⟩, hy_ne⟩ := (accPt_iff_nhds.mp hacc) _ hball
  have hfx_pos : 0 < f x := (hf x).1.lt_of_ne' hy_ne
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hfx_pos] at hy_ball
  have hgt : B + 1 < (f x)⁻¹ := by
    have hmul : (B + 1) * f x < 1 := by
      calc (B + 1) * f x < (B + 1) * (B + 1)⁻¹ := mul_lt_mul_of_pos_left hy_ball hB1_pos
        _ = 1 := mul_inv_cancel₀ hB1_pos.ne'
    exact (lt_inv_comm₀ hB1_pos hfx_pos).mpr hy_ball
  have hgx : piecewiseReciprocal f hf x = (f x)⁻¹ :=
    piecewiseReciprocal_apply_of_ne_zero f hf hy_ne
  have hbound : |(f x)⁻¹| ≤ M := hgx ▸ hM x
  rw [abs_of_pos (inv_pos.mpr hfx_pos)] at hbound
  linarith [le_max_left M 1]

end PiecewiseReciprocal

end BaireOneMap

section ProperSubringCriteria

variable {X : Type*} [TopologicalSpace X]

/-- If `f : C(X, ℝ)` satisfies `0 ≤ f x ≤ 1` for all `x : X` and `0` is an accumulation point of
`Set.range f`, then there exists an unbounded Baire class one function on `X`. -/
theorem exists_not_mem_boundedSubring_of_accPt_zero (f : C(X, ℝ))
    (hf : ∀ x : X, 0 ≤ f x ∧ f x ≤ 1) (hacc : AccPt (0 : ℝ) (𝓟 (Set.range f))) :
    ∃ g : BaireOneMap X, g ∉ BaireOneMap.boundedSubring X :=
  ⟨BaireOneMap.piecewiseReciprocal f hf,
    BaireOneMap.piecewiseReciprocal_notMem_boundedSubring f hf hacc⟩

/-- If `f : C(X, ℝ)` satisfies `0 ≤ f x ≤ 1` for all `x : X` and `0` is an accumulation point of
`Set.range f`, then $B_1^*(X)$ is a strict subring of $B_1(X)$. -/
theorem boundedSubring_lt_top_of_accPt_zero (f : C(X, ℝ)) (hf : ∀ x : X, 0 ≤ f x ∧ f x ≤ 1)
    (hacc : AccPt (0 : ℝ) (𝓟 (Set.range f))) : BaireOneMap.boundedSubring X < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  obtain ⟨g, hg⟩ := exists_not_mem_boundedSubring_of_accPt_zero f hf hacc
  exact hg (htop ▸ Subring.mem_top g)

/-- If `f : C(X, ℝ)` satisfies `0 ≤ f x ≤ 1` for all `x : X` and `0` is an accumulation point of
`Set.range f`, then `BaireOneMap.boundedSubring X ≠ ⊤`. -/
theorem boundedSubring_ne_top_of_accPt_zero (f : C(X, ℝ)) (hf : ∀ x : X, 0 ≤ f x ∧ f x ≤ 1)
    (hacc : AccPt (0 : ℝ) (𝓟 (Set.range f))) : BaireOneMap.boundedSubring X ≠ ⊤ :=
  (boundedSubring_lt_top_of_accPt_zero f hf hacc).ne

/-- On the compact unit interval `[0, 1]`, every real-valued continuous function is bounded:
`ContinuousMap.boundedSubring (Set.Icc (0 : ℝ) 1) = ⊤`. -/
theorem continuousMap_boundedSubring_Icc_zero_one_eq_top :
    ContinuousMap.boundedSubring (Set.Icc (0 : ℝ) 1) = ⊤ :=
  ContinuousMap.boundedSubring_eq_top_iff_isPseudocompact.mpr inferInstance

/-- On the compact unit interval `[0, 1]`, $B_1^*([0, 1])$ is a strict subring of $B_1([0, 1])$,
contrasting with $C^*([0, 1]) = C([0, 1])$. -/
theorem boundedSubring_Icc_zero_one_lt_top :
    BaireOneMap.boundedSubring (Set.Icc (0 : ℝ) 1) < ⊤ := by
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  refine boundedSubring_lt_top_of_accPt_zero f (fun x ↦ x.2) ?_
  have hrange : Set.range f = Set.Icc (0 : ℝ) 1 := by
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  rw [hrange, accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let y : ℝ := min (ε / 2) 1
  have hy_pos : 0 < y := lt_min (half_pos hε) zero_lt_one
  have hy_ball : y ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hy_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact ⟨y, ⟨hball hy_ball, ⟨hy_pos.le, min_le_right _ _⟩⟩, hy_pos.ne'⟩

/-- Inequality form of `boundedSubring_Icc_zero_one_lt_top`:
`BaireOneMap.boundedSubring (Set.Icc (0 : ℝ) 1) ≠ ⊤`. -/
theorem boundedSubring_Icc_zero_one_ne_top :
    BaireOneMap.boundedSubring (Set.Icc (0 : ℝ) 1) ≠ ⊤ :=
  boundedSubring_Icc_zero_one_lt_top.ne

/-- On any finite topological space `X`, every Baire class one function is bounded, so
`BaireOneMap.boundedSubring X = ⊤`. -/
theorem boundedSubring_eq_top_of_finite [Finite X] : BaireOneMap.boundedSubring X = ⊤ :=
  SetLike.ext fun f ↦ iff_of_true
    (BaireOneMap.mem_boundedSubring_iff_isBounded_range.mpr (Set.finite_range f).isBounded)
    trivial

/-! ### Topological Consequences of $B_1(X) = B_1^*(X)$ -/

/-- If $B_1^*(X) = B_1(X)$, then for every continuous function `f : C(X, ℝ)` and every real number
`r : ℝ`, `r` cannot be an accumulation point of `Set.range f`, proved by applying the `[0, 1]`
unbounded-reciprocal criterion to `x ↦ min 1 |f x - r|`. -/
theorem not_accPt_range_of_boundedSubring_eq_top (h : BaireOneMap.boundedSubring X = ⊤)
    (f : C(X, ℝ)) (r : ℝ) : ¬ AccPt r (𝓟 (Set.range f)) := by
  intro hacc
  let φ : C(X, ℝ) :=
    ⟨fun x ↦ min 1 |f x - r|, continuous_const.min (f.continuous.sub continuous_const).abs⟩
  have hφ_bounds : ∀ x : X, 0 ≤ φ x ∧ φ x ≤ 1 := fun x ↦
    ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  have hacc0 : AccPt (0 : ℝ) (𝓟 (Set.range φ)) := by
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    let δ : ℝ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    obtain ⟨y, ⟨hy_ball, ⟨x, rfl⟩⟩, hy_ne⟩ :=
      (accPt_iff_nhds.mp hacc) _ (Metric.ball_mem_nhds r hδ)
    rw [Metric.mem_ball, Real.dist_eq] at hy_ball
    have habs_pos : 0 < |f x - r| := abs_pos.mpr (sub_ne_zero.mpr hy_ne)
    have habs_lt_one : |f x - r| < 1 := hy_ball.trans_le (min_le_right ε 1)
    have habs_lt_ε : |f x - r| < ε := hy_ball.trans_le (min_le_left ε 1)
    have hφx : φ x = |f x - r| := min_eq_right habs_lt_one.le
    refine ⟨φ x, ⟨hball ?_, Set.mem_range_self x⟩, hφx ▸ habs_pos.ne'⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hφx, abs_of_pos habs_pos]
    exact habs_lt_ε
  exact boundedSubring_ne_top_of_accPt_zero φ hφ_bounds hacc0 h

/-- If $B_1^*(X) = B_1(X)$, then `0` cannot be an accumulation point of `Set.range f` for any
`f : C(X, ℝ)`. -/
theorem not_accPt_zero_range_of_boundedSubring_eq_top (h : BaireOneMap.boundedSubring X = ⊤)
    (f : C(X, ℝ)) : ¬ AccPt (0 : ℝ) (𝓟 (Set.range f)) :=
  not_accPt_range_of_boundedSubring_eq_top h f 0

/-- Every preconnected subset `S ⊆ ℝ` containing `a < b` has `a` as an accumulation point. -/
private lemma accPt_of_isPreconnected_of_lt {S : Set ℝ} (hS : IsPreconnected S) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) : AccPt a (𝓟 S) := by
  have hIcc : Set.Icc a b ⊆ S := (isPreconnected_iff_ordConnected.mp hS).out ha hb
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let d : ℝ := min (ε / 2) (b - a)
  have hd_pos : 0 < d := lt_min (half_pos hε) (sub_pos.mpr hab)
  let y : ℝ := a + d
  have hy_ball : y ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : y - a = d := by dsimp only [y]; ring
    rw [hsub, abs_of_pos hd_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hy_Icc : y ∈ Set.Icc a b :=
    ⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith [min_le_right (ε / 2) (b - a)]⟩
  exact ⟨y, ⟨hball hy_ball, hIcc hy_Icc⟩, by dsimp only [y]; linarith⟩

/-- If $B_1^*(X) = B_1(X)$ and `X` admits a nonconstant continuous real-valued function, then `X`
is not preconnected. -/
theorem not_preconnectedSpace_of_boundedSubring_eq_top (hb : BaireOneMap.boundedSubring X = ⊤)
    (hf : ∃ f : C(X, ℝ), ∃ x y : X, f x ≠ f y) : ¬ PreconnectedSpace X := by
  intro hconn
  obtain ⟨f, x, y, hxy⟩ := hf
  have hpre : IsPreconnected (Set.range f) := isPreconnected_range f.continuous
  rcases hxy.lt_or_gt with hlt | hgt
  · exact not_accPt_range_of_boundedSubring_eq_top hb f (f x)
      (accPt_of_isPreconnected_of_lt hpre (Set.mem_range_self x) (Set.mem_range_self y) hlt)
  · exact not_accPt_range_of_boundedSubring_eq_top hb f (f y)
      (accPt_of_isPreconnected_of_lt hpre (Set.mem_range_self y) (Set.mem_range_self x) hgt)

/-- If $B_1^*(X) = B_1(X)$ and `X` admits a nonconstant continuous real-valued function, then `X`
is not connected. -/
theorem not_connectedSpace_of_boundedSubring_eq_top (hb : BaireOneMap.boundedSubring X = ⊤)
    (hf : ∃ f : C(X, ℝ), ∃ x y : X, f x ≠ f y) : ¬ ConnectedSpace X :=
  fun hconn ↦ not_preconnectedSpace_of_boundedSubring_eq_top hb hf hconn.toPreconnectedSpace

/-- If $B_1^*(X) = B_1(X)$, then `X` is pseudocompact (`TopologicalSpace.IsPseudocompact X`). -/
theorem isPseudocompact_of_boundedSubring_eq_top (h : BaireOneMap.boundedSubring X = ⊤) :
    TopologicalSpace.IsPseudocompact X := by
  rw [TopologicalSpace.isPseudocompact_iff]
  intro f
  have hmem : BaireOneMap.ofContinuousMap f ∈ BaireOneMap.boundedSubring X :=
    h ▸ Subring.mem_top _
  exact BaireOneMap.mem_boundedSubring_iff_isBounded_range.mp hmem

/-- If $B_1^*(X) = B_1(X)$, then every continuous real-valued function on `X` is bounded
(`ContinuousMap.boundedSubring X = ⊤`). -/
theorem continuousMap_boundedSubring_eq_top_of_boundedSubring_eq_top
    (h : BaireOneMap.boundedSubring X = ⊤) : ContinuousMap.boundedSubring X = ⊤ :=
  ContinuousMap.boundedSubring_eq_top_iff_isPseudocompact.mpr
    (isPseudocompact_of_boundedSubring_eq_top h)

/-! ### Functionally Hausdorff Spaces, Total Disconnectedness, and the Rational Counterexample -/

/-- A topological space `X` is functionally Hausdorff (completely Hausdorff) if and only if any
two distinct points `x ≠ y` in `X` are completely separated by a `[0, 1]`-valued continuous
function `f : C(X, ℝ)` satisfying `f x = 0` and `f y = 1`. -/
theorem isFunctionallyHausdorff_iff_forall_ne_exists_continuous_zero_one :
    TopologicalSpace.IsFunctionallyHausdorff X ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        ∃ f : C(X, ℝ), f x = 0 ∧ f y = 1 ∧ ∀ z : X, 0 ≤ f z ∧ f z ≤ 1 := by
  rw [TopologicalSpace.isFunctionallyHausdorff_iff]
  refine ⟨fun hX x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨g, hgy⟩ := hX hxy
    have hdiff : g y - g x ≠ 0 := sub_ne_zero.mpr hgy.symm
    let f : C(X, ℝ) :=
      ⟨fun z ↦ max 0 (min 1 ((g z - g x) / (g y - g x))),
        continuous_const.max (continuous_const.min
          ((g.continuous.sub continuous_const).div_const _))⟩
    refine ⟨f, ?_, ?_, fun z ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    · change max (0 : ℝ) (min 1 ((g x - g x) / (g y - g x))) = 0
      simp
    · change max (0 : ℝ) (min 1 ((g y - g x) / (g y - g x))) = 1
      simp [div_self hdiff]
  · obtain ⟨f, hfx, hfy, _⟩ := h hxy
    exact ⟨f, by rw [hfx, hfy]; exact zero_ne_one⟩

/-- Any functionally Hausdorff (completely Hausdorff) space `X` satisfying $B_1^*(X) = B_1(X)$ is
totally disconnected. -/
theorem totallyDisconnectedSpace_of_isFunctionallyHausdorff_of_boundedSubring_eq_top
    (hH : TopologicalSpace.IsFunctionallyHausdorff X) (hb : BaireOneMap.boundedSubring X = ⊤) :
    TotallyDisconnectedSpace X := by
  refine ⟨fun C _ hC x hx y hy ↦ ?_⟩
  by_contra hxy
  obtain ⟨f, hfx, hfy, _⟩ :=
    isFunctionallyHausdorff_iff_forall_ne_exists_continuous_zero_one.mp hH hxy
  have hpre : IsPreconnected (f '' C) := hC.image f f.continuous.continuousOn
  have h0 : (0 : ℝ) ∈ f '' C := ⟨x, hx, hfx⟩
  have h1 : (1 : ℝ) ∈ f '' C := ⟨y, hy, hfy⟩
  have hacc_img : AccPt (0 : ℝ) (𝓟 (f '' C)) :=
    accPt_of_isPreconnected_of_lt hpre h0 h1 zero_lt_one
  have hacc_range : AccPt (0 : ℝ) (𝓟 (Set.range f)) :=
    hacc_img.mono (principal_mono.mpr (Set.image_subset_range f C))
  exact not_accPt_zero_range_of_boundedSubring_eq_top hb f hacc_range

/-- In a functionally Hausdorff space `X` with $B_1^*(X) = B_1(X)$, every connected component is a
singleton. -/
theorem connectedComponent_eq_singleton_of_isFunctionallyHausdorff_of_boundedSubring_eq_top
    (hH : TopologicalSpace.IsFunctionallyHausdorff X) (hb : BaireOneMap.boundedSubring X = ⊤)
    (x : X) : connectedComponent x = {x} := by
  have : TotallyDisconnectedSpace X :=
    totallyDisconnectedSpace_of_isFunctionallyHausdorff_of_boundedSubring_eq_top hH hb
  exact connectedComponent_eq_singleton x

end ProperSubringCriteria

section RationalCounterexample

/-- The space `ℚ` of rational numbers is functionally Hausdorff. -/
theorem isFunctionallyHausdorff_rat : TopologicalSpace.IsFunctionallyHausdorff ℚ :=
  TopologicalSpace.isFunctionallyHausdorff_real.of_continuous_injective
    Rat.continuous_coe_real Rat.cast_injective

/-- The continuous inclusion `(↑) : ℚ → ℝ` defines an unbounded Baire class one function on `ℚ`. -/
theorem ratCast_notMem_boundedSubring :
    BaireOneMap.ofContinuousMap ⟨Rat.cast, Rat.continuous_coe_real⟩ ∉
      BaireOneMap.boundedSubring ℚ := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 0)
  have hle : |((n : ℚ) : ℝ)| ≤ M := hM (n : ℚ)
  rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)] at hle
  linarith [le_max_left M 0]

/-- `ℚ` admits an unbounded real-valued continuous function (`ContinuousMap.boundedSubring ℚ ≠ ⊤`).
-/
theorem continuousMap_boundedSubring_rat_ne_top : ContinuousMap.boundedSubring ℚ ≠ ⊤ := by
  intro htop
  have hmem : (⟨Rat.cast, Rat.continuous_coe_real⟩ : C(ℚ, ℝ)) ∈ ContinuousMap.boundedSubring ℚ :=
    htop ▸ Subring.mem_top _
  obtain ⟨M, hM⟩ := ContinuousMap.mem_boundedSubring_iff.mp hmem
  exact ratCast_notMem_boundedSubring ⟨M, hM⟩

/-- On `ℚ`, the bounded Baire class one subring $B_1^*(\mathbb{Q})$ is strictly contained in
$B_1(\mathbb{Q})$. -/
theorem boundedSubring_rat_lt_top : BaireOneMap.boundedSubring ℚ < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  exact ratCast_notMem_boundedSubring (htop ▸ Subring.mem_top _)

/-- On `ℚ`, `BaireOneMap.boundedSubring ℚ ≠ ⊤`. -/
theorem boundedSubring_rat_ne_top : BaireOneMap.boundedSubring ℚ ≠ ⊤ :=
  boundedSubring_rat_lt_top.ne

/-- Witness that the converse of total disconnectedness fails: `ℚ` is both functionally Hausdorff
and totally disconnected, yet $B_1^*(\mathbb{Q}) \neq B_1(\mathbb{Q})$. -/
theorem exists_isFunctionallyHausdorff_totallyDisconnected_boundedSubring_ne_top :
    ∃ (X : Type) (_ : TopologicalSpace X),
      TopologicalSpace.IsFunctionallyHausdorff X ∧
        TotallyDisconnectedSpace X ∧
        BaireOneMap.boundedSubring X ≠ ⊤ :=
  ⟨ℚ, inferInstance, isFunctionallyHausdorff_rat, inferInstance, boundedSubring_rat_ne_top⟩

end RationalCounterexample

/-! ### Ring Homomorphisms Are Lattice Homomorphisms and Preserve Boundedness -/

namespace BaireOneMap

section Sqrt

variable {Y : Type*} [TopologicalSpace Y]

/-- Pointwise square root of `f : BaireOneMap Y` via postcomposition with `Real.sqrt`. -/
noncomputable def sqrt (f : BaireOneMap Y) : BaireOneMap Y :=
  compContinuous ⟨Real.sqrt, Real.continuous_sqrt⟩ f

/-- Unfolds `BaireOneMap.sqrt` on the underlying function. -/
theorem sqrt_def (f : BaireOneMap Y) : ⇑f.sqrt = Real.sqrt ∘ ⇑f :=
  rfl

@[simp, grind =]
theorem sqrt_apply (f : BaireOneMap Y) (y : Y) : f.sqrt y = Real.sqrt (f y) :=
  rfl

/-- Every nonnegative `f : BaireOneMap Y` is the square of `f.sqrt`. -/
theorem sqrt_mul_sqrt {f : BaireOneMap Y} (hf : 0 ≤ f) : f.sqrt * f.sqrt = f := by
  ext y
  exact Real.mul_self_sqrt (hf y)

/-- Pointwise square root preserves membership in `boundedSubring Y`. -/
theorem sqrt_mem_boundedSubring {f : BaireOneMap Y} (hf : f ∈ boundedSubring Y) :
    f.sqrt ∈ boundedSubring Y := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨Real.sqrt |M|, fun y ↦ ?_⟩
  rw [sqrt_apply, abs_of_nonneg (Real.sqrt_nonneg (f y))]
  exact Real.sqrt_le_sqrt ((le_abs_self (f y)).trans ((hM y).trans (le_abs_self M)))

end Sqrt

end BaireOneMap

section RingHomToLatticeHom

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pointwise identity `(a ⊔ b) + (a ⊔ b) = (a + b) + |a - b|` in `ℝ`. -/
private lemma real_two_sup_eq (a b : ℝ) : (a ⊔ b) + (a ⊔ b) = (a + b) + |a - b| := by
  rcases le_total a b with h | h
  · rw [sup_eq_right.mpr h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [sup_eq_left.mpr h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Pointwise identity `(a ⊓ b) + (a ⊓ b) = (a + b) - |a - b|` in `ℝ`. -/
private lemma real_two_inf_eq (a b : ℝ) : (a ⊓ b) + (a ⊓ b) = (a + b) - |a - b| := by
  rcases le_total a b with h | h
  · rw [inf_eq_left.mpr h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [inf_eq_right.mpr h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Every ring homomorphism `t : BaireOneMap Y →+* BaireOneMap X` maps nonnegative functions to
nonnegative functions. -/
theorem ringHom_nonneg (t : BaireOneMap Y →+* BaireOneMap X) {f : BaireOneMap Y} (hf : 0 ≤ f) :
    0 ≤ t f := by
  rw [← BaireOneMap.sqrt_mul_sqrt hf, map_mul]
  intro x
  exact mul_self_nonneg (t f.sqrt x)

/-- Every ring homomorphism `t : BaireOneMap Y →+* BaireOneMap X` is monotone. -/
theorem ringHom_monotone (t : BaireOneMap Y →+* BaireOneMap X) : Monotone t := by
  intro f g hfg
  have hsub : 0 ≤ t (g - f) := ringHom_nonneg t (sub_nonneg.mpr hfg)
  rwa [map_sub, sub_nonneg] at hsub

/-- Every ring homomorphism `t : BaireOneMap Y →+* BaireOneMap X` preserves pointwise modulus:
`t |f| = |t f|`. -/
theorem ringHom_map_abs (t : BaireOneMap Y →+* BaireOneMap X) (f : BaireOneMap Y) :
    t |f| = |t f| := by
  have habs_nonneg : 0 ≤ t |f| := ringHom_nonneg t (fun y ↦ abs_nonneg (f y))
  have habs_sq : |f| * |f| = f * f := by
    ext y
    exact abs_mul_abs_self (f y)
  have hmap_sq : t |f| * t |f| = t f * t f := by
    rw [← map_mul, habs_sq, map_mul]
  ext x
  have hx_sq : t |f| x * t |f| x = |t f x| * |t f x| := by
    calc t |f| x * t |f| x = (t f * t f) x := DFunLike.congr_fun hmap_sq x
      _ = t f x * t f x := rfl
      _ = |t f x| * |t f x| := (abs_mul_abs_self (t f x)).symm
  exact (mul_self_inj (habs_nonneg x) (abs_nonneg (t f x))).mp hx_sq

/-- Every ring homomorphism `t : BaireOneMap Y →+* BaireOneMap X` preserves binary suprema. -/
theorem ringHom_map_sup (t : BaireOneMap Y →+* BaireOneMap X) (f g : BaireOneMap Y) :
    t (f ⊔ g) = t f ⊔ t g := by
  have hid : (f ⊔ g) + (f ⊔ g) = (f + g) + |f - g| := by
    ext y
    exact real_two_sup_eq (f y) (g y)
  have hmap := congrArg t hid
  rw [map_add, map_add, map_add, ringHom_map_abs, map_sub] at hmap
  ext x
  have hx := DFunLike.congr_fun hmap x
  have htfg := real_two_sup_eq (t f x) (t g x)
  change t (f ⊔ g) x + t (f ⊔ g) x = (t f x + t g x) + |t f x - t g x| at hx
  change t (f ⊔ g) x = t f x ⊔ t g x
  linarith

/-- Every ring homomorphism `t : BaireOneMap Y →+* BaireOneMap X` preserves binary infima. -/
theorem ringHom_map_inf (t : BaireOneMap Y →+* BaireOneMap X) (f g : BaireOneMap Y) :
    t (f ⊓ g) = t f ⊓ t g := by
  have hid : (f ⊓ g) + (f ⊓ g) = (f + g) - |f - g| := by
    ext y
    exact real_two_inf_eq (f y) (g y)
  have hmap := congrArg t hid
  rw [map_add, map_sub, map_add, ringHom_map_abs, map_sub] at hmap
  ext x
  have hx := DFunLike.congr_fun hmap x
  have htfg := real_two_inf_eq (t f x) (t g x)
  change t (f ⊓ g) x + t (f ⊓ g) x = (t f x + t g x) - |t f x - t g x| at hx
  change t (f ⊓ g) x = t f x ⊓ t g x
  linarith

/-- Bundled lattice homomorphism induced by any ring homomorphism
`t : BaireOneMap Y →+* BaireOneMap X`. -/
def ringHomToLatticeHom (t : BaireOneMap Y →+* BaireOneMap X) :
    LatticeHom (BaireOneMap Y) (BaireOneMap X) where
  toFun := t
  map_sup' := ringHom_map_sup t
  map_inf' := ringHom_map_inf t

/-- Unfolds `ringHomToLatticeHom` on the underlying function. -/
theorem ringHomToLatticeHom_def (t : BaireOneMap Y →+* BaireOneMap X) :
    ⇑(ringHomToLatticeHom t) = ⇑t :=
  rfl

@[simp, grind =]
theorem ringHomToLatticeHom_apply (t : BaireOneMap Y →+* BaireOneMap X) (f : BaireOneMap Y) :
    ringHomToLatticeHom t f = t f :=
  rfl

/-- Every ring homomorphism `t : BaireOneMap.boundedSubring Y →+* BaireOneMap X` maps nonnegative
bounded Baire class one functions to nonnegative functions. -/
theorem boundedRingHom_nonneg (t : BaireOneMap.boundedSubring Y →+* BaireOneMap X)
    {f : BaireOneMap.boundedSubring Y} (hf : 0 ≤ f) : 0 ≤ t f := by
  let s : BaireOneMap.boundedSubring Y :=
    ⟨(f : BaireOneMap Y).sqrt, BaireOneMap.sqrt_mem_boundedSubring f.2⟩
  have hsq : s * s = f := by
    apply Subtype.ext
    exact BaireOneMap.sqrt_mul_sqrt hf
  rw [← hsq, map_mul]
  intro x
  exact mul_self_nonneg (t s x)

/-- Every ring homomorphism `t : BaireOneMap.boundedSubring Y →+* BaireOneMap X` is monotone. -/
theorem boundedRingHom_monotone (t : BaireOneMap.boundedSubring Y →+* BaireOneMap X) :
    Monotone t := by
  intro f g hfg
  have hsub : 0 ≤ t (g - f) := boundedRingHom_nonneg t (sub_nonneg.mpr hfg)
  rwa [map_sub, sub_nonneg] at hsub

/-- Every ring homomorphism `t : BaireOneMap.boundedSubring Y →+* BaireOneMap X` preserves
modulus: `t |f| = |t f|`. -/
theorem boundedRingHom_map_abs (t : BaireOneMap.boundedSubring Y →+* BaireOneMap X)
    (f : BaireOneMap.boundedSubring Y) : t |f| = |t f| := by
  have habs_nonneg : 0 ≤ t |f| :=
    boundedRingHom_nonneg t (show 0 ≤ (|f| : BaireOneMap.boundedSubring Y) from
      fun y ↦ abs_nonneg ((f : BaireOneMap Y) y))
  have habs_sq : |f| * |f| = f * f := by
    apply Subtype.ext
    ext y
    exact abs_mul_abs_self ((f : BaireOneMap Y) y)
  have hmap_sq : t |f| * t |f| = t f * t f := by
    rw [← map_mul, habs_sq, map_mul]
  ext x
  have hx_sq : t |f| x * t |f| x = |t f x| * |t f x| := by
    calc t |f| x * t |f| x = (t f * t f) x := DFunLike.congr_fun hmap_sq x
      _ = t f x * t f x := rfl
      _ = |t f x| * |t f x| := (abs_mul_abs_self (t f x)).symm
  exact (mul_self_inj (habs_nonneg x) (abs_nonneg (t f x))).mp hx_sq

/-- Every ring homomorphism `t : BaireOneMap.boundedSubring Y →+* BaireOneMap X` preserves binary
suprema. -/
theorem boundedRingHom_map_sup (t : BaireOneMap.boundedSubring Y →+* BaireOneMap X)
    (f g : BaireOneMap.boundedSubring Y) : t (f ⊔ g) = t f ⊔ t g := by
  have hid : (f ⊔ g) + (f ⊔ g) = (f + g) + |f - g| := by
    apply Subtype.ext
    ext y
    exact real_two_sup_eq ((f : BaireOneMap Y) y) ((g : BaireOneMap Y) y)
  have hmap := congrArg t hid
  rw [map_add, map_add, map_add, boundedRingHom_map_abs, map_sub] at hmap
  ext x
  have hx := DFunLike.congr_fun hmap x
  have htfg := real_two_sup_eq (t f x) (t g x)
  change t (f ⊔ g) x + t (f ⊔ g) x = (t f x + t g x) + |t f x - t g x| at hx
  change t (f ⊔ g) x = t f x ⊔ t g x
  linarith

/-- Every ring homomorphism `t : BaireOneMap.boundedSubring Y →+* BaireOneMap X` preserves binary
infima. -/
theorem boundedRingHom_map_inf (t : BaireOneMap.boundedSubring Y →+* BaireOneMap X)
    (f g : BaireOneMap.boundedSubring Y) : t (f ⊓ g) = t f ⊓ t g := by
  have hid : (f ⊓ g) + (f ⊓ g) = (f + g) - |f - g| := by
    apply Subtype.ext
    ext y
    exact real_two_inf_eq ((f : BaireOneMap Y) y) ((g : BaireOneMap Y) y)
  have hmap := congrArg t hid
  rw [map_add, map_sub, map_add, boundedRingHom_map_abs, map_sub] at hmap
  ext x
  have hx := DFunLike.congr_fun hmap x
  have htfg := real_two_inf_eq (t f x) (t g x)
  change t (f ⊓ g) x + t (f ⊓ g) x = (t f x + t g x) - |t f x - t g x| at hx
  change t (f ⊓ g) x = t f x ⊓ t g x
  linarith

/-- Bundled lattice homomorphism induced by any ring homomorphism
`t : BaireOneMap.boundedSubring Y →+* BaireOneMap X`. -/
def boundedRingHomToLatticeHom (t : BaireOneMap.boundedSubring Y →+* BaireOneMap X) :
    LatticeHom (BaireOneMap.boundedSubring Y) (BaireOneMap X) where
  toFun := t
  map_sup' := boundedRingHom_map_sup t
  map_inf' := boundedRingHom_map_inf t

/-- Unfolds `boundedRingHomToLatticeHom` on the underlying function. -/
theorem boundedRingHomToLatticeHom_def (t : BaireOneMap.boundedSubring Y →+* BaireOneMap X) :
    ⇑(boundedRingHomToLatticeHom t) = ⇑t :=
  rfl

@[simp, grind =]
theorem boundedRingHomToLatticeHom_apply (t : BaireOneMap.boundedSubring Y →+* BaireOneMap X)
    (f : BaireOneMap.boundedSubring Y) : boundedRingHomToLatticeHom t f = t f :=
  rfl

end RingHomToLatticeHom

/-! ### Preservation of Boundedness, Non-Surjectivity, Isomorphism, and Surjectivity on $B_1^*$ -/

section BoundedPreservationAndCorollaries

/-- Every ring homomorphism `t : BaireOneMap Y →+* BaireOneMap X` maps bounded Baire class one
functions to bounded Baire class one functions. -/
theorem ringHom_maps_boundedSubring {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (t : BaireOneMap Y →+* BaireOneMap X) {f : BaireOneMap Y}
    (hf : f ∈ BaireOneMap.boundedSubring Y) : t f ∈ BaireOneMap.boundedSubring X := by
  obtain ⟨M, hM⟩ := BaireOneMap.mem_boundedSubring_iff.mp hf
  obtain ⟨n, hn⟩ := exists_nat_ge M
  have hle : |f| ≤ (n : BaireOneMap Y) := fun y ↦ (hM y).trans hn
  have htle : |t f| ≤ (n : BaireOneMap X) := by
    calc |t f| = t |f| := (ringHom_map_abs t f).symm
      _ ≤ t (n : BaireOneMap Y) := ringHom_monotone t hle
      _ = (n : BaireOneMap X) := map_natCast t n
  exact ⟨n, fun x ↦ htle x⟩

/-- Subring image formulation of boundedness preservation: `(BaireOneMap.boundedSubring Y).map t`
is contained in `BaireOneMap.boundedSubring X`. -/
theorem map_boundedSubring_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (t : BaireOneMap Y →+* BaireOneMap X) :
    (BaireOneMap.boundedSubring Y).map t ≤ BaireOneMap.boundedSubring X := by
  rintro _ ⟨f, hf, rfl⟩
  exact ringHom_maps_boundedSubring t hf

/-- Every ring homomorphism `t : BaireOneMap.boundedSubring Y →+* BaireOneMap X` takes values in
`BaireOneMap.boundedSubring X`. -/
theorem boundedRingHom_mem_boundedSubring {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (t : BaireOneMap.boundedSubring Y →+* BaireOneMap X) (f : BaireOneMap.boundedSubring Y) :
    t f ∈ BaireOneMap.boundedSubring X := by
  obtain ⟨M, hM⟩ := BaireOneMap.mem_boundedSubring_iff.mp f.2
  obtain ⟨n, hn⟩ := exists_nat_ge M
  have hle : |f| ≤ (n : BaireOneMap.boundedSubring Y) :=
    fun y ↦ (hM y).trans hn
  have htle : |t f| ≤ (n : BaireOneMap X) := by
    calc |t f| = t |f| := (boundedRingHom_map_abs t f).symm
      _ ≤ t (n : BaireOneMap.boundedSubring Y) := boundedRingHom_monotone t hle
      _ = (n : BaireOneMap X) := map_natCast t n
  exact ⟨n, fun x ↦ htle x⟩

/-- The range of any ring homomorphism `t : BaireOneMap.boundedSubring Y →+* BaireOneMap X` is
contained in `BaireOneMap.boundedSubring X`. -/
theorem boundedRingHom_range_le_boundedSubring {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (t : BaireOneMap.boundedSubring Y →+* BaireOneMap X) :
    t.range ≤ BaireOneMap.boundedSubring X := by
  rintro _ ⟨f, rfl⟩
  exact boundedRingHom_mem_boundedSubring t f

/-- If a functionally Hausdorff space `X` is not totally disconnected, then no ring homomorphism
`t : BaireOneMap.boundedSubring Y →+* BaireOneMap X` is surjective. -/
theorem not_surjective_boundedRingHom_of_not_totallyDisconnectedSpace {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hH : TopologicalSpace.IsFunctionallyHausdorff X)
    (hnc : ¬ TotallyDisconnectedSpace X) (t : BaireOneMap.boundedSubring Y →+* BaireOneMap X) :
    ¬ Function.Surjective t := by
  intro hsurj
  have hb : BaireOneMap.boundedSubring X = ⊤ := by
    refine SetLike.ext fun g ↦ iff_of_true ?_ trivial
    obtain ⟨f, rfl⟩ := hsurj g
    exact boundedRingHom_mem_boundedSubring t f
  exact hnc (totallyDisconnectedSpace_of_isFunctionallyHausdorff_of_boundedSubring_eq_top hH hb)

/-- If a functionally Hausdorff space `X` is not totally disconnected, then $B_1(X)$ cannot be a
ring-homomorphic image of $B_1^*(Y)$ for any topological space `Y`. -/
theorem not_exists_surjective_boundedRingHom_of_not_totallyDisconnectedSpace {X : Type*}
    [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y]
    (hH : TopologicalSpace.IsFunctionallyHausdorff X) (hnc : ¬ TotallyDisconnectedSpace X) :
    ¬ ∃ t : BaireOneMap.boundedSubring Y →+* BaireOneMap X, Function.Surjective t := by
  rintro ⟨t, hsurj⟩
  exact not_surjective_boundedRingHom_of_not_totallyDisconnectedSpace hH hnc t hsurj

/-- Canonical ring isomorphism `BaireOneMap X ≃+* BaireOneMap.boundedSubring X` when
`BaireOneMap.boundedSubring X = ⊤`. -/
def ringEquivBoundedSubringOfEqTop {X : Type*} [TopologicalSpace X]
    (h : BaireOneMap.boundedSubring X = ⊤) : BaireOneMap X ≃+* BaireOneMap.boundedSubring X where
  toFun f := ⟨f, h.symm ▸ Subring.mem_top f⟩
  invFun f := f.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Unfolds `ringEquivBoundedSubringOfEqTop` after coercion to `BaireOneMap X`. -/
theorem ringEquivBoundedSubringOfEqTop_def {X : Type*} [TopologicalSpace X]
    (h : BaireOneMap.boundedSubring X = ⊤) (f : BaireOneMap X) :
    (ringEquivBoundedSubringOfEqTop h f : BaireOneMap X) = f :=
  rfl

@[simp, grind =]
theorem coe_ringEquivBoundedSubringOfEqTop_apply {X : Type*} [TopologicalSpace X]
    (h : BaireOneMap.boundedSubring X = ⊤) (f : BaireOneMap X) :
    (ringEquivBoundedSubringOfEqTop h f : BaireOneMap X) = f :=
  rfl

/-- $B_1(X)$ and $B_1^*(X)$ are isomorphic as rings if and only if $B_1^*(X) = B_1(X)$. -/
theorem nonempty_ringEquiv_boundedSubring_iff {X : Type*} [TopologicalSpace X] :
    Nonempty (BaireOneMap X ≃+* BaireOneMap.boundedSubring X) ↔
      BaireOneMap.boundedSubring X = ⊤ := by
  refine ⟨fun ⟨e⟩ ↦ SetLike.ext fun g ↦ iff_of_true ?_ trivial,
    fun h ↦ ⟨ringEquivBoundedSubringOfEqTop h⟩⟩
  have hmem := boundedRingHom_mem_boundedSubring e.symm.toRingHom (e g)
  simpa using hmem

/-- Symmetric ring-isomorphism characterization: `Nonempty (BaireOneMap.boundedSubring X ≃+*
BaireOneMap X)` holds if and only if `BaireOneMap.boundedSubring X = ⊤`. -/
theorem nonempty_boundedSubring_ringEquiv_iff {X : Type*} [TopologicalSpace X] :
    Nonempty (BaireOneMap.boundedSubring X ≃+* BaireOneMap X) ↔
      BaireOneMap.boundedSubring X = ⊤ :=
  ⟨fun ⟨e⟩ ↦ nonempty_ringEquiv_boundedSubring_iff.mp ⟨e.symm⟩,
    fun h ↦ ⟨(ringEquivBoundedSubringOfEqTop h).symm⟩⟩

/-- If `t : BaireOneMap Y →+* BaireOneMap X` satisfies `BaireOneMap.boundedSubring X ≤ t.range`,
then every `g ∈ BaireOneMap.boundedSubring X` is the image `t f` of some
`f ∈ BaireOneMap.boundedSubring Y`. -/
theorem exists_mem_boundedSubring_map_eq_of_boundedSubring_le_range {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (t : BaireOneMap Y →+* BaireOneMap X)
    (ht : BaireOneMap.boundedSubring X ≤ t.range) {g : BaireOneMap X}
    (hg : g ∈ BaireOneMap.boundedSubring X) :
    ∃ f ∈ BaireOneMap.boundedSubring Y, t f = g := by
  obtain ⟨f₀, hf₀⟩ := ht hg
  obtain ⟨M, hM⟩ := BaireOneMap.mem_boundedSubring_iff.mp hg
  obtain ⟨n, hn⟩ := exists_nat_ge M
  let f : BaireOneMap Y := (-(n : BaireOneMap Y) ⊔ f₀) ⊓ (n : BaireOneMap Y)
  have hf_mem : f ∈ BaireOneMap.boundedSubring Y := by
    refine BaireOneMap.mem_boundedSubring_of_le
      ((BaireOneMap.boundedSubring Y).neg_mem (natCast_mem (BaireOneMap.boundedSubring Y) n))
      (natCast_mem (BaireOneMap.boundedSubring Y) n) ?_ inf_le_right
    refine le_inf le_sup_left fun y ↦ ?_
    change -(n : ℝ) ≤ (n : ℝ)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨f, hf_mem, ?_⟩
  have hg_lo : -(n : BaireOneMap X) ≤ g := fun x ↦ by
    change -(n : ℝ) ≤ g x
    exact (abs_le.mp ((hM x).trans hn)).1
  have hg_hi : g ≤ (n : BaireOneMap X) := fun x ↦ (le_abs_self (g x)).trans ((hM x).trans hn)
  calc t f = t ((-(n : BaireOneMap Y) ⊔ f₀) ⊓ (n : BaireOneMap Y)) := rfl
    _ = (t (-(n : BaireOneMap Y)) ⊔ t f₀) ⊓ t (n : BaireOneMap Y) := by
        rw [ringHom_map_inf, ringHom_map_sup]
    _ = (-(n : BaireOneMap X) ⊔ g) ⊓ (n : BaireOneMap X) := by
        rw [map_neg, map_natCast, hf₀]
    _ = g ⊓ (n : BaireOneMap X) := by rw [sup_eq_right.mpr hg_lo]
    _ = g := inf_eq_left.mpr hg_hi

/-- If `t : BaireOneMap Y →+* BaireOneMap X` satisfies `BaireOneMap.boundedSubring X ≤ t.range`,
then `t` maps $B_1^*(Y)$ onto $B_1^*(X)$:
`(BaireOneMap.boundedSubring Y).map t = BaireOneMap.boundedSubring X`. -/
theorem map_boundedSubring_eq_of_boundedSubring_le_range {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (t : BaireOneMap Y →+* BaireOneMap X)
    (ht : BaireOneMap.boundedSubring X ≤ t.range) :
    (BaireOneMap.boundedSubring Y).map t = BaireOneMap.boundedSubring X :=
  le_antisymm (map_boundedSubring_le t) fun _ hg ↦
    Subring.mem_map.mpr (exists_mem_boundedSubring_map_eq_of_boundedSubring_le_range t ht hg)

/-- Canonical restriction of a ring homomorphism `t : BaireOneMap Y →+* BaireOneMap X` to a ring
homomorphism `BaireOneMap.boundedSubring Y →+* BaireOneMap.boundedSubring X`. -/
def restrictBoundedSubring {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (t : BaireOneMap Y →+* BaireOneMap X) :
    BaireOneMap.boundedSubring Y →+* BaireOneMap.boundedSubring X where
  toFun f := ⟨t f, ringHom_maps_boundedSubring t f.2⟩
  map_one' := Subtype.ext (map_one t)
  map_mul' f g := Subtype.ext (map_mul t (f : BaireOneMap Y) (g : BaireOneMap Y))
  map_zero' := Subtype.ext (map_zero t)
  map_add' f g := Subtype.ext (map_add t (f : BaireOneMap Y) (g : BaireOneMap Y))

/-- Unfolds `restrictBoundedSubring` after coercion to `BaireOneMap X`. -/
theorem restrictBoundedSubring_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (t : BaireOneMap Y →+* BaireOneMap X) (f : BaireOneMap.boundedSubring Y) :
    (restrictBoundedSubring t f : BaireOneMap X) = t f :=
  rfl

@[simp, grind =]
theorem coe_restrictBoundedSubring_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (t : BaireOneMap Y →+* BaireOneMap X) (f : BaireOneMap.boundedSubring Y) :
    (restrictBoundedSubring t f : BaireOneMap X) = t f :=
  rfl

/-- For any ring homomorphism `t : BaireOneMap Y →+* BaireOneMap X`, the induced restriction
`restrictBoundedSubring t : BaireOneMap.boundedSubring Y →+* BaireOneMap.boundedSubring X` is
surjective if and only if `BaireOneMap.boundedSubring X ≤ t.range`. -/
theorem surjective_restrictBoundedSubring_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (t : BaireOneMap Y →+* BaireOneMap X) :
    Function.Surjective (restrictBoundedSubring t) ↔ BaireOneMap.boundedSubring X ≤ t.range := by
  refine ⟨fun hsurj g hg ↦ ?_, fun ht ⟨g, hg⟩ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hsurj ⟨g, hg⟩
    exact ⟨f, congrArg Subtype.val hf⟩
  · obtain ⟨f, hf_mem, htf⟩ := exists_mem_boundedSubring_map_eq_of_boundedSubring_le_range t ht hg
    exact ⟨⟨f, hf_mem⟩, Subtype.ext htf⟩

end BoundedPreservationAndCorollaries

end Papers.arxiv_1811_07606
