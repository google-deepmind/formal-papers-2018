module

public import PaperLib.NumberTheory.LSeries.GeneralizedPerron
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_1810_00382.Basic
public import Papers.arxiv_1810_00382.PerronPointCount

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Montoro, "The Hlawka Zeta Function
   as a Respectable Object", arXiv:1810.00382v1 (2018-09-30), https://arxiv.org/abs/1810.00382v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# The Case of the Square and Non-Existence of a Regular Functional Equation

This module formalizes the first part of Section 6 ("The Case of the Square") of Michael Montoro's
*The Hlawka Zeta Function as a Respectable Object* (`arXiv:1810.00382v1`). We compute the Hlawka
zeta function of the centered square $Q = [-1, 1]^2$, establish its $s \mapsto 3/2 - s$
functional equation, prove the convergence half-plane and pole at $s = 1$ for general continuous
radial profiles, and prove that the square admits no regular Selberg-type Gamma-factor functional
equation for $s \mapsto 1 - s$ pairing it with any continuous star domain.

## Main declarations

- `Papers.arxiv_1810_00382.squareRadius`: radial profile of the square $Q = [-1, 1]^2$, with
  `starDomain_squareRadius`, `rayParam_squareRadius`, `tSeq_squareRadius`, `aSeq_squareRadius`,
  and `hlawkaZeta_squareRadius`.
- `Papers.arxiv_1810_00382.completedHlawkaZeta`,
  `Papers.arxiv_1810_00382.completedSquareZeta`: Gamma-completed Hlawka zeta function
  $Z_r^*(s) = \pi^{-s}\Gamma(s)Z_r(s)$ and the completed square zeta satisfying the
  $s \mapsto 3/2 - s$ functional equation `completedSquareZeta_three_halves_sub`.
- `Papers.arxiv_1810_00382.hlawkaZeta_abscissa_limit`,
  `Papers.arxiv_1810_00382.hlawkaZeta_converges_iff`,
  `Papers.arxiv_1810_00382.hlawkaZeta_tendsto_atTop_nhdsGT_one`,
  `Papers.arxiv_1810_00382.hlawkaZeta_meromorphicOrderAt_one_lt_zero`: abscissa of convergence
  $\gamma = 1$ and pole at $s = 1$ for arbitrary continuous star domains.
- `Papers.arxiv_1810_00382.exists_infinitely_many_int_of_half_add_int_mem`,
  `Papers.arxiv_1810_00382.exists_hlawkaZeta_ne_zero_of_re_gt`,
  `Papers.arxiv_1810_00382.regularFEFactor`,
  `Papers.arxiv_1810_00382.square_no_regular_functional_equation`,
  `Papers.arxiv_1810_00382.square_no_regular_functional_equation_forall`: arithmetic-progression
  pole lemma, zero-free right half-plane, regular Selberg-type Gamma factor, and non-existence of
  any regular $s \mapsto 1 - s$ functional equation for the unit square.

## Source correspondence

- `HlawkaZetaFunction.tex`, Section 6 (lines 843–935):
  - Square $Q = [-1, 1]^2$, $t_k = k$, $a_k = 8k$, $Z_Q(s) = 8\zeta(2s - 1)$, and
    $s \mapsto 3/2 - s$ functional equation (Eq. (11), lines 845–852): `completedHlawkaZeta`,
    `squareRadius`, `starDomain_squareRadius`, `tSeq_squareRadius`, `aSeq_squareRadius`,
    `hlawkaZeta_squareRadius`, `completedSquareZeta`, `completedSquareZeta_three_halves_sub`.
  - Regular functional equation Eq. (12) and Theorem 36 (lines 853–867, 912–932):
    `regularFEFactor`, `exists_hlawkaZeta_ne_zero_of_re_gt`,
    `square_no_regular_functional_equation`, `square_no_regular_functional_equation_forall`.
  - Lemma 37 and Proposition 38 (lines 875–896): `hlawkaZeta_abscissa_limit`,
    `hlawkaZeta_converges_iff`, `hlawkaZeta_tendsto_atTop_nhdsGT_one`,
    `not_differentiableAt_one_of_eq_hlawkaZeta`, `hlawkaZeta_meromorphicOrderAt_one_lt_zero`.
  - Lemma 39 (lines 900–905): `exists_infinitely_many_int_of_half_add_int_mem`.
-/
public section

open Complex Filter Topology
open scoped Pointwise Real

namespace Papers.arxiv_1810_00382

/-! ### 1. The Square $Q = [-1, 1]^2$ and Its $s \mapsto 3/2 - s$ Functional Equation -/

section Square

private theorem max_abs_cos_sin_pos (θ : Real.Angle) :
    0 < max |Real.Angle.cos θ| |Real.Angle.sin θ| := by
  by_contra hle
  push Not at hle
  have hcos0 : Real.Angle.cos θ = 0 :=
    abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
  have hsin0 : Real.Angle.sin θ = 0 :=
    abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
  have hsq := Real.Angle.cos_sq_add_sin_sq θ
  rw [hcos0, hsin0] at hsq
  norm_num at hsq

/-- Radial profile `θ ↦ (max |cos θ| |sin θ|)⁻¹` of the centered square `[-1, 1]²`. -/
noncomputable def squareRadius : C(Real.Angle, Set.Ioi (0 : ℝ)) :=
  ⟨fun θ ↦ ⟨(max |Real.Angle.cos θ| |Real.Angle.sin θ|)⁻¹, inv_pos.mpr (max_abs_cos_sin_pos θ)⟩,
    Continuous.subtype_mk
      (((Real.Angle.continuous_cos.abs.max Real.Angle.continuous_sin.abs)).inv₀
        fun θ ↦ (max_abs_cos_sin_pos θ).ne') _⟩

/-- Unapplied real-valued unfolding of `squareRadius`. -/
theorem squareRadius_def :
    (fun θ : Real.Angle ↦ (squareRadius θ : ℝ)) =
      fun θ ↦ (max |Real.Angle.cos θ| |Real.Angle.sin θ|)⁻¹ := by
  rfl

/-- Real value of `squareRadius` at angle `θ`. -/
@[simp]
theorem squareRadius_apply (θ : Real.Angle) :
    (squareRadius θ : ℝ) = (max |Real.Angle.cos θ| |Real.Angle.sin θ|)⁻¹ := by
  rfl

private theorem norm_div_squareRadius (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ / (squareRadius (polarAngle2 v) : ℝ) = max |v 0| |v 1| := by
  rw [squareRadius_apply, div_inv_eq_mul, mul_max_of_nonneg _ _ (norm_nonneg v)]
  have h0 : ‖v‖ * |Real.Angle.cos (polarAngle2 v)| = |v 0| := by
    rw [← abs_of_nonneg (norm_nonneg v), ← abs_mul, norm_mul_cos_polarAngle2]
  have h1 : ‖v‖ * |Real.Angle.sin (polarAngle2 v)| = |v 1| := by
    rw [← abs_of_nonneg (norm_nonneg v), ← abs_mul, norm_mul_sin_polarAngle2]
  rw [h0, h1]

/-- The star domain of `squareRadius` is the centered unit-radius square
`{v ∈ ℝ² | max |v 0| |v 1| ≤ 1}`. -/
@[simp]
theorem starDomain_squareRadius (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ starDomain squareRadius ↔ max |v 0| |v 1| ≤ 1 := by
  have hrpos : 0 < (squareRadius (polarAngle2 v) : ℝ) := (squareRadius (polarAngle2 v)).2
  rw [mem_starDomain_iff, ← div_le_one hrpos, norm_div_squareRadius]

/-- Coordinate-interval characterization of `starDomain squareRadius` as `[-1, 1] × [-1, 1]`. -/
theorem mem_starDomain_squareRadius_iff_Icc (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ starDomain squareRadius ↔ v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [starDomain_squareRadius, max_le_iff, abs_le, abs_le]
  rfl

/-- For every integer lattice point `p ∈ ℤ × ℤ`, `rayParam squareRadius p` equals
`max p.1.natAbs p.2.natAbs`. -/
@[simp]
theorem rayParam_squareRadius (p : ℤ × ℤ) :
    rayParam squareRadius p = (max p.1.natAbs p.2.natAbs : ℝ) := by
  by_cases hp : p = 0
  · subst hp
    simp [rayParam_zero]
  · rw [rayParam_eq_norm_div squareRadius hp, norm_div_squareRadius]
    have habs : ∀ m : ℤ, |(m : ℝ)| = (m.natAbs : ℝ) := fun m ↦ by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [latticeVec_apply_zero, latticeVec_apply_one, habs, habs]

/-- For the centered square `[-1, 1]²`, the ordered ray-parameter sequence is `t_k = k + 1`
(0-indexed, corresponding to `t_k = k` for `k ≥ 1`). -/
@[simp]
theorem tSeq_squareRadius (k : ℕ) : tSeq squareRadius k = (k + 1 : ℝ) := by
  have hfun : tSeq squareRadius = fun n : ℕ ↦ (n + 1 : ℝ) := by
    refine Real.eq_of_strictMono_range_eq (tSeq_strictMono squareRadius)
      (fun a b hab ↦ by linarith [Nat.cast_lt (α := ℝ).mpr hab]) ?_
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (aSeq_pos squareRadius n)
      obtain ⟨hp0, hray⟩ :=
        (mem_boundaryLatticeFinset_iff_rayParam_eq squareRadius (tSeq_pos squareRadius n)).mp hp
      rw [← hray, rayParam_squareRadius]
      have hpos : 0 < max p.1.natAbs p.2.natAbs := by
        by_contra h0
        push Not at h0
        have h1 : p.1 = 0 := Int.natAbs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans h0)
          (Nat.zero_le _))
        have h2 : p.2 = 0 := Int.natAbs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans h0)
          (Nat.zero_le _))
        exact hp0 (Prod.ext h1 h2)
      refine ⟨max p.1.natAbs p.2.natAbs - 1, ?_⟩
      have hsucc : max p.1.natAbs p.2.natAbs - 1 + 1 = max p.1.natAbs p.2.natAbs :=
        Nat.sub_add_cancel hpos
      dsimp only
      exact_mod_cast hsucc
    · rintro ⟨n, rfl⟩
      rw [range_tSeq]
      have hp0 : (((n + 1 : ℤ), (0 : ℤ)) : ℤ × ℤ) ≠ 0 := by
        intro h
        have h1 : (n : ℤ) + 1 = 0 := congr_arg Prod.fst h
        omega
      have hmem : rayParam squareRadius ((n + 1 : ℤ), 0) ∈ rayParamRange squareRadius :=
        ⟨⟨((n + 1 : ℤ), 0), hp0⟩, rfl⟩
      have heq : rayParam squareRadius ((n + 1 : ℤ), 0) = (n + 1 : ℝ) := by
        rw [rayParam_squareRadius]
        have hnat : ((n : ℤ) + 1).natAbs = n + 1 := by
          have : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
          rw [this, Int.natAbs_natCast]
        simp only [hnat, Int.natAbs_zero, Nat.cast_add, Nat.cast_one,
          Nat.cast_zero, max_eq_left_iff]
        positivity
      rwa [heq] at hmem
  exact congr_fun hfun k

private def squareBox (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)

private theorem mem_squareBox_iff (n : ℕ) (p : ℤ × ℤ) :
    p ∈ squareBox n ↔ max p.1.natAbs p.2.natAbs ≤ n := by
  simp only [squareBox, Finset.mem_product, Finset.mem_Icc, max_le_iff]
  omega

private theorem card_squareBox (n : ℕ) : (squareBox n).card = (2 * n + 1) ^ 2 := by
  simp only [squareBox, Finset.card_product, Int.card_Icc]
  have h : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [h, sq]

/-- For the centered square `[-1, 1]²`, the boundary lattice-point multiplicity is
`a_k = 8 * (k + 1)` (0-indexed, corresponding to `a_k = 8 * k` for `k ≥ 1`). -/
@[simp]
theorem aSeq_squareRadius (k : ℕ) : aSeq squareRadius k = 8 * (k + 1) := by
  have hsub : squareBox k ⊆ squareBox (k + 1) := by
    intro p hp
    rw [mem_squareBox_iff] at hp ⊢
    omega
  have hset : boundaryLatticeFinset squareRadius (tSeq squareRadius k) =
      squareBox (k + 1) \ squareBox k := by
    ext p
    rw [tSeq_squareRadius,
      mem_boundaryLatticeFinset_iff_rayParam_eq squareRadius (by positivity),
      rayParam_squareRadius, Finset.mem_sdiff, mem_squareBox_iff, mem_squareBox_iff]
    constructor
    · rintro ⟨_, hmax⟩
      have hm : max p.1.natAbs p.2.natAbs = k + 1 := by exact_mod_cast hmax
      omega
    · rintro ⟨hle, hgt⟩
      have hm : max p.1.natAbs p.2.natAbs = k + 1 := by omega
      refine ⟨?_, by exact_mod_cast hm⟩
      rintro rfl
      simp at hm
  have hsq : (2 * (k + 1) + 1) ^ 2 = (2 * k + 1) ^ 2 + 8 * (k + 1) := by ring
  rw [aSeq_apply, hset, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    card_squareBox, card_squareBox, hsq]
  omega

/-- For `Re(s) > 1`, the Hlawka zeta function of the centered square `[-1, 1]²` equals
`8 * riemannZeta (2 * s - 1)`. -/
theorem hlawkaZeta_squareRadius {s : ℂ} (hs : 1 < s.re) :
    hlawkaZeta squareRadius s = 8 * riemannZeta (2 * s - 1) := by
  rw [hlawkaZeta_eq_tDirichletSeries squareRadius hs, LSeries.tDirichletSeries_apply]
  have h2s : 1 < (2 * s - 1).re := by
    simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
    linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h2s, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [aSeq_squareRadius, tSeq_squareRadius]
  let z : ℂ := (k : ℂ) + 1
  have hz : z ≠ 0 := Nat.cast_add_one_ne_zero k
  have hcast_a : ((8 * (k + 1) : ℕ) : ℂ) = 8 * z := by
    simp [z]
  have hcast_t : (((k : ℝ) + 1 : ℝ) : ℂ) = z := by
    simp [z]
  rw [hcast_a, hcast_t]
  have hpow : 1 / z ^ (2 * s - 1) = z * z ^ (-(2 * s)) := by
    have hexp : -(2 * s - 1) = (1 : ℂ) + -(2 * s) := by ring
    rw [one_div, ← cpow_neg, hexp, cpow_add _ _ hz, cpow_one]
  change 8 * z * z ^ (-(2 * s)) = 8 * (1 / z ^ (2 * s - 1))
  rw [hpow, mul_assoc]

/-- Gamma-completed Hlawka zeta function `Z_r^*(s) = π^(-s) * Γ(s) * Z_r(s)`. -/
noncomputable def completedHlawkaZeta (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) : ℂ :=
  (π : ℂ) ^ (-s) * Complex.Gamma s * hlawkaZeta r s

/-- Unapplied defining equation of `completedHlawkaZeta`. -/
theorem completedHlawkaZeta_def (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    completedHlawkaZeta r = fun s : ℂ ↦ (π : ℂ) ^ (-s) * Complex.Gamma s * hlawkaZeta r s := by
  rfl

/-- Pointwise evaluation of `completedHlawkaZeta`. -/
@[simp]
theorem completedHlawkaZeta_apply (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) :
    completedHlawkaZeta r s = (π : ℂ) ^ (-s) * Complex.Gamma s * hlawkaZeta r s := by
  rfl

/-- Completed zeta function `8 * completedRiemannZeta (2 * s - 1)` of the centered square,
meromorphic on `ℂ` and invariant under `s ↦ 3 / 2 - s`. -/
noncomputable def completedSquareZeta (s : ℂ) : ℂ :=
  8 * completedRiemannZeta (2 * s - 1)

/-- Unapplied defining equation of `completedSquareZeta`. -/
theorem completedSquareZeta_def :
    completedSquareZeta = fun s : ℂ ↦ 8 * completedRiemannZeta (2 * s - 1) := by
  rfl

/-- Pointwise evaluation of `completedSquareZeta`. -/
@[simp]
theorem completedSquareZeta_apply (s : ℂ) :
    completedSquareZeta s = 8 * completedRiemannZeta (2 * s - 1) := by
  rfl

/-- For `Re(s) > 1`, `completedSquareZeta s` equals
`Gammaℝ (2 * s - 1) * hlawkaZeta squareRadius s`. -/
theorem completedSquareZeta_eq_gammaℝ_mul {s : ℂ} (hs : 1 < s.re) :
    completedSquareZeta s = Complex.Gammaℝ (2 * s - 1) * hlawkaZeta squareRadius s := by
  have hre : 0 < (2 * s - 1).re := by
    simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
    linarith
  have hne0 : 2 * s - 1 ≠ 0 := fun h ↦ by simp [h] at hre
  have hGne : Complex.Gammaℝ (2 * s - 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre
  rw [completedSquareZeta_apply, hlawkaZeta_squareRadius hs,
    riemannZeta_def_of_ne_zero hne0]
  field_simp [hGne]

/-- Symmetric functional equation `s ↦ 3 / 2 - s` for the completed square zeta function. -/
theorem completedSquareZeta_three_halves_sub (s : ℂ) :
    completedSquareZeta (3 / 2 - s) = completedSquareZeta s := by
  rw [completedSquareZeta_apply, completedSquareZeta_apply]
  have harg : 2 * (3 / 2 - s) - 1 = 1 - (2 * s - 1) := by ring
  rw [harg, completedRiemannZeta_one_sub]

/-- Explicit `s ↦ 3 / 2 - s` functional equation for `8 * riemannZeta (2 * s - 1)`. -/
theorem squareZeta_three_halves_sub {s : ℂ} (hs1 : s ≠ 1)
    (hsn : ∀ n : ℕ, 2 * s - 1 ≠ -(n : ℂ)) :
    8 * riemannZeta (2 * (3 / 2 - s) - 1) =
      2 * (2 * (π : ℂ)) ^ (-(2 * s - 1)) * Complex.Gamma (2 * s - 1) *
        Complex.cos ((π : ℂ) * (2 * s - 1) / 2) * (8 * riemannZeta (2 * s - 1)) := by
  have hw1 : 2 * s - 1 ≠ 1 := by
    intro h
    apply hs1
    linear_combination h / 2
  have harg : 2 * (3 / 2 - s) - 1 = 1 - (2 * s - 1) := by ring
  rw [harg, riemannZeta_one_sub hsn hw1]
  ring

end Square

/-! ### 2. Abscissa of Convergence and Pole at $s = 1$ (Lemma 37 & Proposition 38) -/

section AbscissaAndPole

/-- **Lemma 37 (Abscissa formula)**: for any continuous positive radius function `r`,
`log (∑_{n ≤ k} a_n) / (2 * log t_k) → 1` as `k → ∞`. -/
theorem hlawkaZeta_abscissa_limit (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    Tendsto
      (fun k : ℕ ↦
        Real.log (∑ n ∈ Finset.range (k + 1), (aSeq r n : ℝ)) / (2 * Real.log (tSeq r k)))
      atTop (𝓝 1) := by
  obtain ⟨c₁, c₂, X₀, hc₁, hc₂, _, hgrowth⟩ := quadraticGrowth_hlawkaZeta r
  have hlim :=
    LSeries.tendsto_log_tSummatory_seq_div_two_mul_log (tendsto_tSeq_atTop r) hc₁ hc₂ hgrowth
  refine hlim.congr fun k ↦ ?_
  have hsum : (∑' n : ℕ, if tSeq r n ≤ tSeq r k then (aSeq r n : ℝ) else 0) =
      ∑ n ∈ Finset.range (k + 1), (aSeq r n : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hn
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ((tSeq_strictMono r).monotone hn))
    · intro n hn
      rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hn
      exact ite_eq_right_iff.mpr fun hle ↦
        False.elim ((not_le_of_gt ((tSeq_strictMono r) hn)) hle)
  rw [hsum]

/-- **Lemma 37 (Exact half-plane of convergence)**: the generalized `t`-Dirichlet series of
`hlawkaZeta r` converges at `s` if and only if `1 < s.re`. -/
theorem hlawkaZeta_converges_iff (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) :
    1 < s.re ↔ Summable fun k : ℕ ↦ (aSeq r k : ℂ) * ((tSeq r k : ℝ) : ℂ) ^ (-(2 * s)) :=
  (summable_tDirichletSeries_hlawkaZeta_iff r s).symm

/-- **Proposition 38 (Real-axis blowup as `σ → 1⁺`)**: `(hlawkaZeta r σ).re → +∞` as `σ → 1⁺`. -/
theorem hlawkaZeta_tendsto_atTop_nhdsGT_one (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    Tendsto (fun σ : ℝ ↦ (hlawkaZeta r (σ : ℂ)).re) (𝓝[>] 1) atTop := by
  obtain ⟨c₁, c₂, X₀, hc₁, hc₂, hX₀, hgrowth⟩ := quadraticGrowth_hlawkaZeta r
  have hlim := LSeries.tendsto_tDirichletSeries_two_mul_nhdsGT_one
    (tSeq_strictMono r) (tSeq_pos r 0) (tendsto_tSeq_atTop r) (fun k ↦ Nat.cast_nonneg _)
    hc₁ hc₂ hX₀ hgrowth
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  have hre : 1 < (σ : ℂ).re := by simpa using hσ
  rw [hlawkaZeta_eq_tDirichletSeries r hre, LSeries.tDirichletSeries_apply]
  have hcast : (∑' k : ℕ, (aSeq r k : ℂ) * ((tSeq r k : ℝ) : ℂ) ^ (-(2 * (σ : ℂ)))) =
      ((∑' k : ℕ, (aSeq r k : ℝ) * (tSeq r k) ^ (-2 * σ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    have hexp : -(2 * (σ : ℂ)) = ((-2 * σ : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, ← Complex.ofReal_cpow (tSeq_pos r k).le, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [hcast, ofReal_re]

/-- **Proposition 38 (Singularity at `s = 1`)**: no function `F : ℂ → ℂ` agreeing with
`hlawkaZeta r` on `{s | 1 < s.re}` near `1` can be complex-differentiable at `s = 1`. -/
theorem not_differentiableAt_one_of_eq_hlawkaZeta (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {F : ℂ → ℂ} (hFeq : ∀ᶠ s : ℂ in 𝓝 1, 1 < s.re → F s = hlawkaZeta r s) :
    ¬ DifferentiableAt ℂ F 1 := by
  obtain ⟨c₁, c₂, X₀, hc₁, hc₂, hX₀, hgrowth⟩ := quadraticGrowth_hlawkaZeta r
  refine LSeries.not_differentiableAt_of_eq_tDirichletSeries_two_mul
    (tSeq_strictMono r) (tSeq_pos r 0) (tendsto_tSeq_atTop r) (fun k ↦ Nat.cast_nonneg _)
    hc₁ hc₂ hX₀ hgrowth ?_
  filter_upwards [hFeq] with s hs hre
  rw [hs hre, hlawkaZeta_eq_tDirichletSeries r hre]
  rfl

/-- **Proposition 38 (Meromorphic pole at `s = 1`)**: any function `F : ℂ → ℂ` meromorphic at
`s = 1` that agrees with `hlawkaZeta r` on `{s | 1 < s.re}` near `1` has a pole at `s = 1`
(`meromorphicOrderAt F 1 < 0`). -/
theorem hlawkaZeta_meromorphicOrderAt_one_lt_zero (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {F : ℂ → ℂ} (hFm : MeromorphicAt F 1)
    (hFeq : ∀ᶠ s : ℂ in 𝓝 1, 1 < s.re → F s = hlawkaZeta r s) :
    meromorphicOrderAt F 1 < 0 := by
  obtain ⟨c₁, c₂, X₀, hc₁, hc₂, hX₀, hgrowth⟩ := quadraticGrowth_hlawkaZeta r
  refine LSeries.meromorphicOrderAt_lt_zero_of_eq_tDirichletSeries_two_mul
    (tSeq_strictMono r) (tSeq_pos r 0) (tendsto_tSeq_atTop r) (fun k ↦ Nat.cast_nonneg _)
    hc₁ hc₂ hX₀ hgrowth hFm ?_
  filter_upwards [hFeq] with s hs hre
  rw [hs hre, hlawkaZeta_eq_tDirichletSeries r hre]
  rfl

end AbscissaAndPole

/-! ### 3. Arithmetic Progression Pole Lemma (Lemma 39) -/

section ArithmeticProgressionLemma

/-- **Lemma 39**: if a ray `S = {((k : ℝ) - k₀) / β + 1 | k : ℕ}` (`β > 0`) contains a
half-integer `1 / 2 + ℓ` (`ℓ : ℤ`), then `S` contains infinitely many integers strictly greater
than `1 / 2 + ℓ`. -/
theorem exists_infinitely_many_int_of_half_add_int_mem (k₀ : ℕ) {β : ℝ} (hβ : 0 < β) (ℓ : ℤ)
    (hmem : (1 / 2 : ℝ) + (ℓ : ℝ) ∈ {x : ℝ | ∃ k : ℕ, x = ((k : ℝ) - (k₀ : ℝ)) / β + 1}) :
    {m : ℤ | (m : ℝ) ∈ {x : ℝ | ∃ k : ℕ, x = ((k : ℝ) - (k₀ : ℝ)) / β + 1} ∧
      (1 / 2 : ℝ) + (ℓ : ℝ) < (m : ℝ)}.Infinite := by
  obtain ⟨k₁, hk₁⟩ := hmem
  have hdiv : ((k₁ : ℝ) - (k₀ : ℝ)) / β = ((2 * ℓ - 1 : ℤ) : ℝ) / 2 := by
    push_cast
    linarith
  let d : ℕ := ((k₁ : ℤ) - (k₀ : ℤ)).natAbs
  let q : ℕ := (2 * ℓ - 1).natAbs
  have hq_pos : 0 < q := Int.natAbs_pos.mpr (by omega)
  have habs_d : |(k₁ : ℝ) - (k₀ : ℝ)| = (d : ℝ) := by
    have hsub : (k₁ : ℝ) - (k₀ : ℝ) = (((k₁ : ℤ) - (k₀ : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [hsub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs_q : |((2 * ℓ - 1 : ℤ) : ℝ)| = (q : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hdβ : (d : ℝ) / β = (q : ℝ) / 2 := by
    have h := congr_arg abs hdiv
    rwa [abs_div, abs_of_pos hβ, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      habs_d, habs_q] at h
  let N₀ : ℕ := (ℓ + 1).toNat
  let f : ℕ → ℤ := fun n ↦ (((n + N₀ + 1) * q + 1 : ℕ) : ℤ)
  have hf_inj : Function.Injective f := by
    intro n₁ n₂ hn
    have hn' : (n₁ + N₀ + 1) * q + 1 = (n₂ + N₀ + 1) * q + 1 := Int.ofNat.inj hn
    have hmul : (n₁ + N₀ + 1) * q = (n₂ + N₀ + 1) * q := by omega
    have hadd : n₁ + N₀ + 1 = n₂ + N₀ + 1 := Nat.mul_right_cancel hq_pos hmul
    omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun n ↦ ⟨?_, ?_⟩
  · refine ⟨k₀ + 2 * (n + N₀ + 1) * d, ?_⟩
    have hnum : ((k₀ + 2 * (n + N₀ + 1) * d : ℕ) : ℝ) - (k₀ : ℝ) =
        2 * ((n + N₀ + 1 : ℕ) : ℝ) * (d : ℝ) := by
      push_cast
      ring
    calc ((f n : ℤ) : ℝ)
        = (((n + N₀ + 1) * q + 1 : ℕ) : ℝ) := by simp [f]
      _ = 2 * ((n + N₀ + 1 : ℕ) : ℝ) * ((q : ℝ) / 2) + 1 := by push_cast; ring
      _ = 2 * ((n + N₀ + 1 : ℕ) : ℝ) * ((d : ℝ) / β) + 1 := by rw [← hdβ]
      _ = (2 * ((n + N₀ + 1 : ℕ) : ℝ) * (d : ℝ)) / β + 1 := by ring
      _ = (((k₀ + 2 * (n + N₀ + 1) * d : ℕ) : ℝ) - (k₀ : ℝ)) / β + 1 := by rw [hnum]
  · have hN₀_le : N₀ ≤ (n + N₀ + 1) * q := by
      calc N₀ ≤ (n + N₀ + 1) * 1 := by omega
        _ ≤ (n + N₀ + 1) * q := Nat.mul_le_mul_left _ hq_pos
    have hℓ_le : ℓ + 1 ≤ f n := by
      have h1 : ℓ + 1 ≤ (N₀ : ℤ) := Int.self_le_toNat _
      have h2 : (N₀ : ℤ) ≤ f n := by
        dsimp only [f]
        omega
      exact h1.trans h2
    have hreal : (ℓ : ℝ) + 1 ≤ (f n : ℝ) := by exact_mod_cast hℓ_le
    linarith

end ArithmeticProgressionLemma

/-! ### 4. Zero-Free Half-Plane and Non-Existence of a Regular Functional Equation (Theorem 36) -/

section NoRegularFunctionalEquation

private theorem continuousAt_hlawkaZeta (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {z : ℂ} (hz : 1 < z.re) : ContinuousAt (hlawkaZeta r) z := by
  let σ₁ : ℝ := (1 + z.re) / 2
  let σ₂ : ℝ := z.re + 1
  have hσ₁ : 1 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₂ : 1 < σ₂ := by dsimp [σ₂]; linarith
  let U : Set ℂ := {s : ℂ | σ₁ < s.re ∧ s.re < σ₂}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hzU : z ∈ U := ⟨by dsimp [σ₁]; linarith, by dsimp [σ₂]; linarith⟩
  let g : ℕ → ℂ → ℂ := fun k s ↦ (aSeq r k : ℂ) * ((tSeq r k : ℝ) : ℂ) ^ (-(2 * s))
  let u₁ : ℕ → ℝ := fun k ↦ ‖g k (σ₁ : ℂ)‖
  let u₂ : ℕ → ℝ := fun k ↦ ‖g k (σ₂ : ℂ)‖
  have hu₁ : Summable u₁ :=
    summable_norm_tDirichletSeries_hlawkaZeta r (by simpa using hσ₁)
  have hu₂ : Summable u₂ :=
    summable_norm_tDirichletSeries_hlawkaZeta r (by simpa using hσ₂)
  have hg_cont : ∀ k : ℕ, ContinuousOn (g k) U := by
    intro k
    have ht0 : ((tSeq r k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (tSeq_pos r k).ne'
    have hfun : g k = fun s : ℂ ↦
        (aSeq r k : ℂ) * Complex.exp (Complex.log ((tSeq r k : ℝ) : ℂ) * -(2 * s)) := by
      ext s
      simp only [g, Complex.cpow_def_of_ne_zero ht0]
    rw [hfun]
    fun_prop
  have hg_bound : ∀ k : ℕ, ∀ s ∈ U, ‖g k s‖ ≤ u₁ k + u₂ k := by
    intro k s hs
    have htk : 0 < tSeq r k := tSeq_pos r k
    have hnorm : ∀ w : ℂ, ‖g k w‖ = (aSeq r k : ℝ) * (tSeq r k) ^ (-2 * w.re) := by
      intro w
      simp [g, Complex.norm_cpow_eq_rpow_re_of_pos htk]
    dsimp only [u₁, u₂]
    rw [hnorm s, hnorm (σ₁ : ℂ), hnorm (σ₂ : ℂ)]
    simp only [ofReal_re]
    rcases le_or_gt 1 (tSeq r k) with hge1 | hlt1
    · have hle : (tSeq r k) ^ (-2 * s.re) ≤ (tSeq r k) ^ (-2 * σ₁) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [hs.1])
      have hnn2 : 0 ≤ (aSeq r k : ℝ) * (tSeq r k) ^ (-2 * σ₂) := by positivity
      linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (aSeq r k))]
    · have hinv1 : 1 ≤ (tSeq r k)⁻¹ := by
        rw [one_le_inv₀ htk]
        exact hlt1.le
      have hle : (tSeq r k) ^ (-2 * s.re) ≤ (tSeq r k) ^ (-2 * σ₂) := by
        have h1 : (tSeq r k) ^ (-2 * s.re) = ((tSeq r k)⁻¹) ^ (2 * s.re) := by
          rw [Real.inv_rpow htk.le, ← Real.rpow_neg htk.le]
          ring_nf
        have h2 : (tSeq r k) ^ (-2 * σ₂) = ((tSeq r k)⁻¹) ^ (2 * σ₂) := by
          rw [Real.inv_rpow htk.le, ← Real.rpow_neg htk.le]
          ring_nf
        rw [h1, h2]
        exact Real.rpow_le_rpow_of_exponent_le hinv1 (by linarith [hs.2])
      have hnn1 : 0 ≤ (aSeq r k : ℝ) * (tSeq r k) ^ (-2 * σ₁) := by positivity
      linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (aSeq r k))]
  have htsum_cont : ContinuousOn (fun s ↦ ∑' k : ℕ, g k s) U :=
    continuousOn_tsum hg_cont (hu₁.add hu₂) hg_bound
  have heq : Set.EqOn (hlawkaZeta r) (fun s ↦ ∑' k : ℕ, g k s) U := by
    intro s hs
    have hre : 1 < s.re := hσ₁.trans hs.1
    rw [hlawkaZeta_eq_tDirichletSeries r hre, LSeries.tDirichletSeries_apply]
  exact (htsum_cont.congr heq).continuousAt (hU_open.mem_nhds hzU)

/-- For every continuous positive radius function `r`, `hlawkaZeta r` has no zeros in a right
half-plane `{s : ℂ | σ₀ < s.re}` with `1 < σ₀`. -/
theorem exists_hlawkaZeta_ne_zero_of_re_gt (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    ∃ σ₀ : ℝ, 1 < σ₀ ∧ ∀ s : ℂ, σ₀ < s.re → hlawkaZeta r s ≠ 0 := by
  let t₀ : ℝ := tSeq r 0
  let t₁ : ℝ := tSeq r 1
  have ht₀ : 0 < t₀ := tSeq_pos r 0
  have ht₁ : 0 < t₁ := tSeq_pos r 1
  have ht₀₁ : t₀ < t₁ := tSeq_strictMono r zero_lt_one
  let q : ℝ := t₀ / t₁
  have hq0 : 0 < q := div_pos ht₀ ht₁
  have hq1 : q < 1 := (div_lt_one ht₁).mpr ht₀₁
  have hsum2 : Summable fun k : ℕ ↦ (aSeq r k : ℝ) * (tSeq r k) ^ (-4 : ℝ) := by
    have hs := summable_norm_tDirichletSeries_hlawkaZeta r (s := 2) (by norm_num)
    refine hs.congr fun k ↦ ?_
    rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (tSeq_pos r k)]
    norm_num
  have hsum_tail : Summable fun k : ℕ ↦ (aSeq r (k + 1) : ℝ) * (tSeq r (k + 1)) ^ (-4 : ℝ) :=
    hsum2.comp_injective Nat.succ_injective
  let C : ℝ := t₀ ^ (4 : ℝ) * ∑' k : ℕ, (aSeq r (k + 1) : ℝ) * (tSeq r (k + 1)) ^ (-4 : ℝ)
  have hlim : Tendsto (fun n : ℕ ↦ q ^ n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const C
  obtain ⟨N, hN⟩ :=
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  refine ⟨(N : ℝ) / 2 + 2, by linarith [Nat.cast_nonneg (α := ℝ) N], fun s hs ↦ ?_⟩
  let σ : ℝ := s.re
  have hσ_gt1 : 1 < s.re := by
    have : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
    linarith
  have hsum_s : Summable fun k : ℕ ↦ (aSeq r k : ℂ) * ((tSeq r k : ℝ) : ℂ) ^ (-(2 * s)) :=
    summable_tDirichletSeries_hlawkaZeta r hσ_gt1
  have hsum_norm_s :
      Summable fun k : ℕ ↦ ‖(aSeq r (k + 1) : ℂ) * ((tSeq r (k + 1) : ℝ) : ℂ) ^ (-(2 * s))‖ :=
    (summable_norm_tDirichletSeries_hlawkaZeta r hσ_gt1).comp_injective Nat.succ_injective
  rw [hlawkaZeta_eq_tDirichletSeries r hσ_gt1, LSeries.tDirichletSeries_apply,
    hsum_s.tsum_eq_zero_add]
  let head : ℂ := (aSeq r 0 : ℂ) * ((t₀ : ℝ) : ℂ) ^ (-(2 * s))
  let tail : ℂ := ∑' k : ℕ, (aSeq r (k + 1) : ℂ) * ((tSeq r (k + 1) : ℝ) : ℂ) ^ (-(2 * s))
  change head + tail ≠ 0
  have hhead_lb : 1 ≤ t₀ ^ (2 * σ) * ‖head‖ := by
    have hnorm_head : ‖head‖ = (aSeq r 0 : ℝ) * t₀ ^ (-2 * σ) := by
      simp [head, σ, Complex.norm_cpow_eq_rpow_re_of_pos ht₀]
    rw [hnorm_head]
    have ha0 : (1 : ℝ) ≤ (aSeq r 0 : ℝ) := by exact_mod_cast one_le_aSeq r 0
    have hmul : t₀ ^ (2 * σ) * t₀ ^ (-2 * σ) = 1 := by
      rw [← Real.rpow_add ht₀]
      simp
    calc (1 : ℝ) = 1 * (t₀ ^ (2 * σ) * t₀ ^ (-2 * σ)) := by rw [hmul, mul_one]
      _ ≤ (aSeq r 0 : ℝ) * (t₀ ^ (2 * σ) * t₀ ^ (-2 * σ)) := by gcongr
      _ = t₀ ^ (2 * σ) * ((aSeq r 0 : ℝ) * t₀ ^ (-2 * σ)) := by ring
  have htail_ub : t₀ ^ (2 * σ) * ‖tail‖ ≤ q ^ N * C := by
    have hnorm_tail : ‖tail‖ ≤ ∑' k : ℕ, (aSeq r (k + 1) : ℝ) * (tSeq r (k + 1)) ^ (-2 * σ) := by
      refine (norm_tsum_le_tsum_norm hsum_norm_s).trans_eq (tsum_congr fun k ↦ ?_)
      simp [σ, Complex.norm_cpow_eq_rpow_re_of_pos (tSeq_pos r (k + 1))]
    have hsum_real : Summable fun k : ℕ ↦ (aSeq r (k + 1) : ℝ) * (tSeq r (k + 1)) ^ (-2 * σ) := by
      refine hsum_norm_s.congr fun k ↦ ?_
      simp [σ, Complex.norm_cpow_eq_rpow_re_of_pos (tSeq_pos r (k + 1))]
    calc t₀ ^ (2 * σ) * ‖tail‖
        ≤ t₀ ^ (2 * σ) * ∑' k : ℕ, (aSeq r (k + 1) : ℝ) * (tSeq r (k + 1)) ^ (-2 * σ) :=
          mul_le_mul_of_nonneg_left hnorm_tail (Real.rpow_nonneg ht₀.le _)
      _ = ∑' k : ℕ, t₀ ^ (2 * σ) * ((aSeq r (k + 1) : ℝ) * (tSeq r (k + 1)) ^ (-2 * σ)) :=
          (tsum_mul_left).symm
      _ ≤ ∑' k : ℕ, q ^ N * (t₀ ^ (4 : ℝ) *
            ((aSeq r (k + 1) : ℝ) * (tSeq r (k + 1)) ^ (-4 : ℝ))) := by
          refine hsum_real.mul_left (t₀ ^ (2 * σ)) |>.tsum_le_tsum (fun k ↦ ?_)
            ((hsum_tail.mul_left (t₀ ^ (4 : ℝ))).mul_left (q ^ N))
          let tk := tSeq r (k + 1)
          have htk : 0 < tk := tSeq_pos r (k + 1)
          have ht₁_le : t₁ ≤ tk :=
            (tSeq_strictMono r).monotone (Nat.succ_le_succ (Nat.zero_le k))
          have hqk_le : t₀ / tk ≤ q := div_le_div_of_nonneg_left ht₀.le ht₁ ht₁_le
          have hqk_pos : 0 < t₀ / tk := div_pos ht₀ htk
          have hexp_ge : (N : ℝ) ≤ 2 * σ - 4 := by dsimp [σ]; linarith
          have hexp_nn : 0 ≤ 2 * σ - 4 := le_trans (Nat.cast_nonneg N) hexp_ge
          have hpow1 : (t₀ / tk) ^ (2 * σ - 4) ≤ q ^ (2 * σ - 4) :=
            Real.rpow_le_rpow hqk_pos.le hqk_le hexp_nn
          have hpow2 : q ^ (2 * σ - 4) ≤ q ^ N := by
            rw [← Real.rpow_natCast]
            have hinv : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1.le
            have h1 : q ^ (2 * σ - 4) = ((q⁻¹) ^ (2 * σ - 4))⁻¹ := by
              rw [Real.inv_rpow hq0.le, inv_inv]
            have h2 : q ^ (N : ℝ) = ((q⁻¹) ^ (N : ℝ))⁻¹ := by
              rw [Real.inv_rpow hq0.le, inv_inv]
            rw [h1, h2]
            exact inv_anti₀ (Real.rpow_pos_of_pos (inv_pos.mpr hq0) _)
              (Real.rpow_le_rpow_of_exponent_le hinv hexp_ge)
          have hsplit : t₀ ^ (2 * σ) * tk ^ (-2 * σ) =
              (t₀ / tk) ^ (2 * σ - 4) * (t₀ ^ (4 : ℝ) * tk ^ (-4 : ℝ)) := by
            have hdiv1 : (t₀ / tk) ^ (2 * σ - 4) = t₀ ^ (2 * σ - 4) * tk ^ (-(2 * σ - 4)) := by
              rw [div_eq_mul_inv, Real.mul_rpow ht₀.le (inv_nonneg.mpr htk.le),
                Real.inv_rpow htk.le, Real.rpow_neg htk.le]
            rw [hdiv1]
            have ht0_add : t₀ ^ (2 * σ - 4) * t₀ ^ (4 : ℝ) = t₀ ^ (2 * σ) := by
              rw [← Real.rpow_add ht₀]
              ring_nf
            have htk_add : tk ^ (-(2 * σ - 4)) * tk ^ (-4 : ℝ) = tk ^ (-2 * σ) := by
              rw [← Real.rpow_add htk]
              ring_nf
            symm
            calc t₀ ^ (2 * σ - 4) * tk ^ (-(2 * σ - 4)) * (t₀ ^ (4 : ℝ) * tk ^ (-4 : ℝ))
                = (t₀ ^ (2 * σ - 4) * t₀ ^ (4 : ℝ)) * (tk ^ (-(2 * σ - 4)) * tk ^ (-4 : ℝ)) := by
                  ring
              _ = t₀ ^ (2 * σ) * tk ^ (-2 * σ) := by rw [ht0_add, htk_add]
          calc t₀ ^ (2 * σ) * ((aSeq r (k + 1) : ℝ) * tk ^ (-2 * σ))
              = (aSeq r (k + 1) : ℝ) * (t₀ ^ (2 * σ) * tk ^ (-2 * σ)) := by ring
            _ = (aSeq r (k + 1) : ℝ) *
                  ((t₀ / tk) ^ (2 * σ - 4) * (t₀ ^ (4 : ℝ) * tk ^ (-4 : ℝ))) := by rw [hsplit]
            _ ≤ (aSeq r (k + 1) : ℝ) * (q ^ N * (t₀ ^ (4 : ℝ) * tk ^ (-4 : ℝ))) := by
                  have hle_q := hpow1.trans hpow2
                  have hnn_f : 0 ≤ t₀ ^ (4 : ℝ) * tk ^ (-4 : ℝ) := by positivity
                  gcongr
            _ = q ^ N * (t₀ ^ (4 : ℝ) * ((aSeq r (k + 1) : ℝ) * tk ^ (-4 : ℝ))) := by ring
      _ = q ^ N * C := by rw [tsum_mul_left, tsum_mul_left]
  have hlt : t₀ ^ (2 * σ) * ‖tail‖ < t₀ ^ (2 * σ) * ‖head‖ :=
    lt_of_le_of_lt htail_ub (lt_trans (hN N le_rfl) (lt_of_lt_of_le (by norm_num) hhead_lb))
  intro hzero
  have heq_norm : ‖head‖ = ‖tail‖ := by
    have : head = -tail := eq_neg_of_add_eq_zero_left hzero
    rw [this, norm_neg]
  rw [heq_norm] at hlt
  exact lt_irrefl _ hlt

/-- Gamma-ratio factor `(A ^ (1 - s) * ∏ i, Γ(α_i (1 - s) + μ_i)) / (B ^ s * ∏ j, Γ(β_j s + ω_j))`
appearing in a regular Selberg-type functional equation for `s ↦ 1 - s` (Eq. (12)). -/
noncomputable def regularFEFactor {k K : ℕ} (α : Fin k → ℝ) (β : Fin K → ℝ)
    (μ : Fin k → ℂ) (ω : Fin K → ℂ) (A B : ℂ) (s : ℂ) : ℂ :=
  (A ^ (1 - s) * ∏ i : Fin k, Complex.Gamma ((α i : ℂ) * (1 - s) + μ i)) /
    (B ^ s * ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * s + ω j))

/-- Unapplied defining equation of `regularFEFactor`. -/
theorem regularFEFactor_def {k K : ℕ} (α : Fin k → ℝ) (β : Fin K → ℝ)
    (μ : Fin k → ℂ) (ω : Fin K → ℂ) (A B : ℂ) :
    regularFEFactor α β μ ω A B = fun s : ℂ ↦
      (A ^ (1 - s) * ∏ i : Fin k, Complex.Gamma ((α i : ℂ) * (1 - s) + μ i)) /
        (B ^ s * ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * s + ω j)) := by
  rfl

/-- Pointwise evaluation of `regularFEFactor`. -/
@[simp]
theorem regularFEFactor_apply {k K : ℕ} (α : Fin k → ℝ) (β : Fin K → ℝ)
    (μ : Fin k → ℂ) (ω : Fin K → ℂ) (A B : ℂ) (s : ℂ) :
    regularFEFactor α β μ ω A B s =
      (A ^ (1 - s) * ∏ i : Fin k, Complex.Gamma ((α i : ℂ) * (1 - s) + μ i)) /
        (B ^ s * ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * s + ω j)) := by
  rfl

private theorem eventuallyEq_nhdsNE_of_codiscrete {f g : ℂ → ℂ}
    (h : f =ᶠ[Filter.codiscreteWithin Set.univ] g) (z : ℂ) : f =ᶠ[𝓝[≠] z] g := by
  have hmem : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin Set.univ := h
  have hdisj := (mem_codiscreteWithin.mp hmem) z (Set.mem_univ z)
  rw [Filter.disjoint_principal_right] at hdisj
  filter_upwards [hdisj] with s hs
  by_contra hne
  exact hs ⟨Set.mem_univ s, hne⟩

private theorem analyticAt_cpow_affine {c : ℂ} (hc : c ≠ 0) (a b z : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ c ^ (a * s + b)) z ∧ c ^ (a * z + b) ≠ 0 := by
  have hfun : (fun s : ℂ ↦ c ^ (a * s + b)) =
      fun s : ℂ ↦ Complex.exp (Complex.log c * (a * s + b)) := by
    ext s
    exact Complex.cpow_def_of_ne_zero hc _
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.exp (Complex.log c * (a * s + b)))
      Set.univ := by
    fun_prop
  refine ⟨hfun ▸ hdiff.analyticAt Filter.univ_mem, ?_⟩
  rw [congr_fun hfun z]
  exact Complex.exp_ne_zero _

private theorem meromorphicAt_gamma_affine (a b z : ℂ) :
    MeromorphicAt (fun s : ℂ ↦ Complex.Gamma (a * s + b)) z := by
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ (Complex.Gamma (a * s + b))⁻¹) Set.univ := by
    have hcomp : (fun s : ℂ ↦ (Complex.Gamma (a * s + b))⁻¹) =
        (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) ∘ fun s : ℂ ↦ a * s + b := rfl
    rw [hcomp]
    have hlin : Differentiable ℂ (fun s : ℂ ↦ a * s + b) := by fun_prop
    exact (Complex.differentiable_one_div_Gamma.comp hlin).differentiableOn
  have hmero : MeromorphicAt (fun s : ℂ ↦ (Complex.Gamma (a * s + b))⁻¹)⁻¹ z :=
    (hdiff.analyticAt (Filter.univ_mem : Set.univ ∈ 𝓝 z)).meromorphicAt.inv
  simpa only [Pi.inv_def, inv_inv] using hmero

private theorem meromorphicOrderAt_gamma_affine {a : ℂ} (ha : a ≠ 0) (b z : ℂ) :
    meromorphicOrderAt (fun s : ℂ ↦ Complex.Gamma (a * s + b)) z =
      meromorphicOrderAt Complex.Gamma (a * z + b) := by
  have hg : AnalyticAt ℂ (fun s : ℂ ↦ a * s + b) z := by
    have hd : DifferentiableOn ℂ (fun s : ℂ ↦ a * s + b) Set.univ := by fun_prop
    exact hd.analyticAt Filter.univ_mem
  have hderiv : deriv (fun s : ℂ ↦ a * s + b) z ≠ 0 := by
    have hd : HasDerivAt (fun s : ℂ ↦ a * s + b) a z := by
      simpa using (hasDerivAt_id z |>.const_mul a).add_const b
    rwa [hd.deriv]
  exact meromorphicOrderAt_comp_of_deriv_ne_zero hg hderiv

private theorem meromorphicOrderAt_eq_zero_of_continuousAt_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (hfm : MeromorphicAt f z) (hfc : ContinuousAt f z) (hf0 : f z ≠ 0) :
    meromorphicOrderAt f z = 0 := by
  have hlim : Tendsto f (𝓝[≠] z) (𝓝 (f z)) := hfc.tendsto.mono_left nhdsWithin_le_nhds
  have hnn : 0 ≤ meromorphicOrderAt f z :=
    (tendsto_nhds_iff_meromorphicOrderAt_nonneg hfm).mp ⟨f z, hlim⟩
  have hnp : meromorphicOrderAt f z ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have h0 : Tendsto f (𝓝[≠] z) (𝓝 0) :=
      (tendsto_zero_iff_meromorphicOrderAt_pos hfm).mpr hgt
    exact hf0 (tendsto_nhds_unique hlim h0)
  exact le_antisymm hnp hnn

private theorem eventually_gamma_affine_ne_zero_nhdsNE {a : ℂ} (ha : a ≠ 0) (b z : ℂ) :
    ∀ᶠ s : ℂ in 𝓝[≠] z, Complex.Gamma (a * s + b) ≠ 0 := by
  let δ : ℝ := ‖a‖⁻¹ / 2
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hδ : 0 < δ := by positivity
  let S : Set ℂ := {s : ℂ | Complex.Gamma (a * s + b) = 0} ∩ Metric.ball z δ
  have hsub : S.Subsingleton := by
    rintro s₁ ⟨hs₁, hb₁⟩ s₂ ⟨hs₂, hb₂⟩
    obtain ⟨n₁, hn₁⟩ := (Complex.Gamma_eq_zero_iff _).mp hs₁
    obtain ⟨n₂, hn₂⟩ := (Complex.Gamma_eq_zero_iff _).mp hs₂
    have hdiff_c : ((n₂ : ℂ) - (n₁ : ℂ)) = a * (s₁ - s₂) := by
      linear_combination hn₂ - hn₁
    have hnorm_lt : ‖(n₂ : ℂ) - (n₁ : ℂ)‖ < 1 := by
      rw [hdiff_c, norm_mul]
      have hdist : ‖s₁ - s₂‖ < 2 * δ := by
        rw [← dist_eq_norm]
        calc dist s₁ s₂ ≤ dist s₁ z + dist z s₂ := dist_triangle s₁ z s₂
          _ = dist s₁ z + dist s₂ z := by rw [dist_comm z s₂]
          _ < δ + δ := add_lt_add (Metric.mem_ball.mp hb₁) (Metric.mem_ball.mp hb₂)
          _ = 2 * δ := by ring
      calc ‖a‖ * ‖s₁ - s₂‖ < ‖a‖ * (2 * δ) := mul_lt_mul_of_pos_left hdist ha_pos
        _ = 1 := by dsimp [δ]; field_simp [ha_pos.ne']
    have habs_lt : |(((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℝ)| < 1 := by
      have hcast : ((n₂ : ℂ) - (n₁ : ℂ)) = ((((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℝ) : ℂ) := by
        push_cast; ring
      rwa [hcast, Complex.norm_real, Real.norm_eq_abs] at hnorm_lt
    have heq_n : n₁ = n₂ := by
      have hint : |((n₂ : ℤ) - (n₁ : ℤ))| < 1 := by exact_mod_cast habs_lt
      have hbd := abs_lt.mp hint
      omega
    subst heq_n
    have hmul_eq : a * s₁ + b = a * s₂ + b := hn₁.trans hn₂.symm
    exact mul_left_cancel₀ ha (add_right_cancel hmul_eq)
  have hcompl_nhds : (S \ {z})ᶜ ∈ 𝓝 z :=
    (hsub.finite.sdiff).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem (Metric.ball_mem_nhds z hδ) hcompl_nhds),
    self_mem_nhdsWithin] with s ⟨hs_ball, hs_not⟩ hs_ne
  intro hzero
  exact hs_not ⟨⟨hzero, hs_ball⟩, hs_ne⟩

/-- **Theorem 36 (No regular functional equation for the unit square, strong meromorphic form)**:
there exist no continuous positive radius function `r_star`, function `F : ℂ → ℂ` meromorphic on
`ℂ` agreeing with `hlawkaZeta r_star` on `{Re(s) > 1}`, positive real parameters `α_i, β_j > 0`,
and complex parameters `μ_i, ω_j, A, B` such that
`8 * riemannZeta (2 * s - 1) = regularFEFactor α β μ ω A B s * F (1 - s)` off a discrete set. -/
theorem square_no_regular_functional_equation
    (r_star : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {F : ℂ → ℂ} (hFm : MeromorphicOn F Set.univ)
    (hFeq : ∀ s : ℂ, 1 < s.re → F s = hlawkaZeta r_star s)
    {k K : ℕ} (α : Fin k → ℝ) (hα : ∀ i : Fin k, 0 < α i)
    (β : Fin K → ℝ) (hβ : ∀ j : Fin K, 0 < β j)
    (μ : Fin k → ℂ) (ω : Fin K → ℂ) (A B : ℂ) :
    ¬ ((fun s : ℂ ↦ 8 * riemannZeta (2 * s - 1)) =ᶠ[Filter.codiscreteWithin Set.univ]
      fun s : ℂ ↦ regularFEFactor α β μ ω A B s * F (1 - s)) := by
  intro hFE
  have hAB : A ≠ 0 ∧ B ≠ 0 := by
    have hne0_at_2 : ¬ ((fun s : ℂ ↦ regularFEFactor α β μ ω A B s * F (1 - s)) =ᶠ[𝓝[≠] (2 : ℂ)]
        fun _ ↦ 0) := by
      intro hzero_ev
      have hzeta_zero : (fun s : ℂ ↦ 8 * riemannZeta (2 * s - 1)) =ᶠ[𝓝[≠] (2 : ℂ)] fun _ ↦ 0 :=
        (eventuallyEq_nhdsNE_of_codiscrete hFE 2).trans hzero_ev
      have hcont : ContinuousAt (fun s : ℂ ↦ 8 * riemannZeta (2 * s - 1)) 2 := by
        have h3ne1 : (2 : ℂ) * 2 - 1 ≠ 1 := by norm_num
        have hlin : ContinuousAt (fun s : ℂ ↦ 2 * s - 1) 2 := by fun_prop
        exact continuousAt_const.mul
          (ContinuousAt.comp (f := fun s : ℂ ↦ 2 * s - 1) (g := riemannZeta)
            (differentiableAt_riemannZeta h3ne1).continuousAt hlin)
      have hlim1 : Tendsto (fun s : ℂ ↦ 8 * riemannZeta (2 * s - 1)) (𝓝[≠] 2)
          (𝓝 (8 * riemannZeta (2 * 2 - 1))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (fun s : ℂ ↦ 8 * riemannZeta (2 * s - 1)) (𝓝[≠] 2) (𝓝 0) :=
        tendsto_const_nhds.congr' hzeta_zero.symm
      have heq0 : 8 * riemannZeta 3 = 0 := by
        have h := tendsto_nhds_unique hlim1 hlim2
        norm_num at h
        exact mul_eq_zero_of_right 8 h
      have hne3 : riemannZeta 3 ≠ 0 :=
        riemannZeta_ne_zero_of_one_lt_re (by norm_num : 1 < (3 : ℂ).re)
      exact mul_ne_zero (by norm_num) hne3 heq0
    constructor
    · intro hA0
      apply hne0_at_2
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (2 : ℂ) ≠ 1))]
        with s hs1
      have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
      simp [regularFEFactor_apply, hA0, Complex.zero_cpow h1s]
    · intro hB0
      apply hne0_at_2
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (2 : ℂ) ≠ 0))]
        with s hs0
      simp [regularFEFactor_apply, hB0, Complex.zero_cpow hs0]
  obtain ⟨hA, hB⟩ := hAB
  let LHS : ℂ → ℂ := fun s ↦
    (8 * B ^ (1 - s) * Complex.Gammaℝ (2 * s) * riemannZeta (2 * s)) *
      ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j)
  let RHS : ℂ → ℂ := fun s ↦
    A ^ s * Complex.Gammaℝ (1 - 2 * s) *
      (∏ i : Fin k, Complex.Gamma ((α i : ℂ) * s + μ i)) * F s
  have hord_eq : ∀ z : ℂ, 1 ≤ z.re → meromorphicOrderAt LHS z = meromorphicOrderAt RHS z := by
    intro z hz
    refine meromorphicOrderAt_congr ?_
    have hmap : Tendsto (fun s : ℂ ↦ 1 - s) (𝓝[≠] z) (𝓝[≠] (1 - z)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Set.mem_compl_singleton_iff] at hs ⊢
      intro heq
      apply hs
      linear_combination -heq
    have hpull : ∀ᶠ s : ℂ in 𝓝[≠] z,
        8 * riemannZeta (1 - 2 * s) = regularFEFactor α β μ ω A B (1 - s) * F s := by
      filter_upwards [hmap.eventually (eventuallyEq_nhdsNE_of_codiscrete hFE (1 - z))] with s hs
      have harg : 2 * (1 - s) - 1 = 1 - 2 * s := by ring
      have h1s : 1 - (1 - s) = s := by ring
      simpa [harg, h1s] using hs
    have hre_half : ∀ᶠ s : ℂ in 𝓝[≠] z, (1 / 2 : ℝ) < s.re :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 / 2 : ℝ) < z.re by linarith))
    have hGamma_β : ∀ᶠ s : ℂ in 𝓝[≠] z,
        ∀ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j) ≠ 0 := by
      rw [Filter.eventually_all]
      intro j
      have hβne : -(β j : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hβ j).ne')
      have hev := eventually_gamma_affine_ne_zero_nhdsNE hβne ((β j : ℂ) + ω j) z
      filter_upwards [hev] with s hs
      have hlin : -(β j : ℂ) * s + ((β j : ℂ) + ω j) = (β j : ℂ) * (1 - s) + ω j := by ring
      rwa [← hlin]
    have hGamma_half : ∀ᶠ s : ℂ in 𝓝[≠] z, Complex.Gammaℝ (1 - 2 * s) ≠ 0 := by
      have hev := eventually_gamma_affine_ne_zero_nhdsNE (a := (-1 : ℂ)) (by norm_num) (1 / 2) z
      filter_upwards [hev] with s hs
      rw [Complex.Gammaℝ_def]
      have harg : (1 - 2 * s) / 2 = (-1 : ℂ) * s + 1 / 2 := by ring
      rw [harg]
      exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr
        Real.pi_ne_zero))) hs
    filter_upwards [hpull, hre_half, hGamma_β, hGamma_half] with s hfe hs_re hs_β hs_gh
    have h2s_re : 0 < (2 * s).re := by
      simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      linarith
    have h2s_ne0 : 2 * s ≠ 0 := fun h ↦ by simp [h] at h2s_re
    have h12s_ne0 : 1 - 2 * s ≠ 0 := by
      intro h
      have hre0 := congr_arg Complex.re h
      simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, zero_re] at hre0
      linarith
    have hG2s_ne : Complex.Gammaℝ (2 * s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h2s_re
    have hzeta_fe : Complex.Gammaℝ (1 - 2 * s) * riemannZeta (1 - 2 * s) =
        Complex.Gammaℝ (2 * s) * riemannZeta (2 * s) := by
      rw [riemannZeta_def_of_ne_zero h12s_ne0, riemannZeta_def_of_ne_zero h2s_ne0,
        mul_div_cancel₀ _ hs_gh, mul_div_cancel₀ _ hG2s_ne, completedRiemannZeta_one_sub]
    have hD_ne : B ^ (1 - s) * (∏ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j)) ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hB))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hs_β j)
    rw [regularFEFactor_apply] at hfe
    have h1s : 1 - (1 - s) = s := by ring
    rw [h1s] at hfe
    have hcleared : 8 * (B ^ (1 - s) * ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j)) *
        riemannZeta (1 - 2 * s) =
        A ^ s * (∏ i : Fin k, Complex.Gamma ((α i : ℂ) * s + μ i)) * F s := by
      have hm := congr_arg
        (fun w : ℂ ↦ (B ^ (1 - s) * ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j)) * w)
        hfe
      have hcancel :
          (B ^ (1 - s) * ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j)) *
            ((A ^ s * ∏ i : Fin k, Complex.Gamma ((α i : ℂ) * s + μ i)) /
              (B ^ (1 - s) * ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j)) * F s) =
          (A ^ s * ∏ i : Fin k, Complex.Gamma ((α i : ℂ) * s + μ i)) * F s := by
        rw [← mul_assoc, mul_div_cancel₀ _ hD_ne]
      rw [hcancel] at hm
      linear_combination hm
    dsimp only [LHS, RHS]
    calc (8 * B ^ (1 - s) * Complex.Gammaℝ (2 * s) * riemannZeta (2 * s)) *
          ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j)
        = (Complex.Gammaℝ (2 * s) * riemannZeta (2 * s)) *
            (8 * (B ^ (1 - s) * ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j))) := by
            ring
      _ = (Complex.Gammaℝ (1 - 2 * s) * riemannZeta (1 - 2 * s)) *
            (8 * (B ^ (1 - s) * ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j))) := by
            rw [hzeta_fe]
      _ = Complex.Gammaℝ (1 - 2 * s) *
            (8 * (B ^ (1 - s) * ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j)) *
              riemannZeta (1 - 2 * s)) := by ring
      _ = Complex.Gammaℝ (1 - 2 * s) *
            (A ^ s * (∏ i : Fin k, Complex.Gamma ((α i : ℂ) * s + μ i)) * F s) := by
            rw [hcleared]
      _ = A ^ s * Complex.Gammaℝ (1 - 2 * s) *
            (∏ i : Fin k, Complex.Gamma ((α i : ℂ) * s + μ i)) * F s := by ring
  have hord_LHS : ∀ z : ℂ, 1 ≤ z.re →
      meromorphicOrderAt LHS z =
        ∑ j : Fin K, meromorphicOrderAt Complex.Gamma ((β j : ℂ) * (1 - z) + ω j) := by
    intro z hz
    let gL : ℂ → ℂ := fun s ↦ 8 * B ^ (1 - s) * Complex.Gammaℝ (2 * s) * riemannZeta (2 * s)
    have hgB : AnalyticAt ℂ (fun s : ℂ ↦ B ^ (1 - s)) z ∧ B ^ (1 - z) ≠ 0 := by
      have h := analyticAt_cpow_affine hB (-1) 1 z
      simpa [sub_eq_neg_add, add_comm] using h
    have hgPi : AnalyticAt ℂ (fun s : ℂ ↦ (π : ℂ) ^ (-s)) z ∧ (π : ℂ) ^ (-z) ≠ 0 := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h := analyticAt_cpow_affine hpi (-1) 0 z
      simpa using h
    have hgG : AnalyticAt ℂ Complex.Gamma z ∧ Complex.Gamma z ≠ 0 := by
      have hzne : ∀ n : ℕ, z ≠ -(n : ℂ) := by
        intro n hn
        have hre := congr_arg Complex.re hn
        simp only [neg_re, natCast_re] at hre
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      exact ⟨Complex.analyticAt_Gamma hzne, Complex.Gamma_ne_zero hzne⟩
    have hgGR : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gammaℝ (2 * s)) z ∧
        Complex.Gammaℝ (2 * z) ≠ 0 := by
      have hfun : (fun s : ℂ ↦ Complex.Gammaℝ (2 * s)) =
          fun s : ℂ ↦ (π : ℂ) ^ (-s) * Complex.Gamma s := by
        ext s
        rw [Complex.Gammaℝ_def]
        have h1 : -(2 * s) / 2 = -s := by ring
        have h2 : 2 * s / 2 = s := by ring
        rw [h1, h2]
      refine ⟨hfun ▸ (hgPi.1.mul hgG.1), ?_⟩
      rw [congr_fun hfun z]
      exact mul_ne_zero hgPi.2 hgG.2
    have hgZ : AnalyticAt ℂ (fun s : ℂ ↦ riemannZeta (2 * s)) z ∧ riemannZeta (2 * z) ≠ 0 := by
      have hU : {s : ℂ | (3 / 4 : ℝ) < s.re} ∈ 𝓝 z :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (3 / 4 : ℝ) < z.re by linarith)
      have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ riemannZeta (2 * s))
          {s : ℂ | (3 / 4 : ℝ) < s.re} := by
        intro s (hs : (3 / 4 : ℝ) < s.re)
        have h2s_ne1 : 2 * s ≠ 1 := by
          intro h
          have hre := congr_arg Complex.re h
          simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] at hre
          linarith
        exact ((differentiableAt_riemannZeta h2s_ne1).comp s
          (differentiableAt_id.const_mul 2)).differentiableWithinAt
      have h2z_gt1 : 1 < (2 * z).re := by
        simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
        linarith
      exact ⟨hdiff.analyticAt hU, riemannZeta_ne_zero_of_one_lt_re h2z_gt1⟩
    have hgL_an : AnalyticAt ℂ gL z :=
      (((analyticAt_const.mul hgB.1).mul hgGR.1).mul hgZ.1)
    have hgL_ne : gL z ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hgB.2) hgGR.2) hgZ.2
    have hlhs_eq : LHS = gL * fun s : ℂ ↦
        ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j) := rfl
    rw [hlhs_eq, meromorphicOrderAt_mul_of_ne_zero hgL_an hgL_ne]
    have hprod_eq : (fun s : ℂ ↦ ∏ j : Fin K, Complex.Gamma ((β j : ℂ) * (1 - s) + ω j)) =
        ∏ j ∈ Finset.univ, fun s : ℂ ↦ Complex.Gamma (-(β j : ℂ) * s + ((β j : ℂ) + ω j)) := by
      ext s
      rw [Finset.prod_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring_nf
    rw [hprod_eq, meromorphicOrderAt_prod (fun j _ ↦ meromorphicAt_gamma_affine _ _ z)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hβne : -(β j : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hβ j).ne')
    rw [meromorphicOrderAt_gamma_affine hβne _ z]
    ring_nf
  have hRHS_pole_at_1 : meromorphicOrderAt RHS 1 < 0 := by
    let gR1 : ℂ → ℂ := fun s ↦ A ^ s * Complex.Gammaℝ (1 - 2 * s)
    have hgA1 : AnalyticAt ℂ (fun s : ℂ ↦ A ^ s) 1 ∧ A ^ (1 : ℂ) ≠ 0 := by
      have h := analyticAt_cpow_affine hA 1 0 1
      simpa using h
    have hgGR1 : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gammaℝ (1 - 2 * s)) 1 ∧
        Complex.Gammaℝ (1 - 2 * (1 : ℂ)) ≠ 0 := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hgPi1 := analyticAt_cpow_affine hpi 1 (-1 / 2) 1
      have hne_neg : ∀ n : ℕ, (-1 / 2 : ℂ) ≠ -(n : ℂ) := by
        intro n hn
        have h2 := congr_arg (fun w : ℂ ↦ (2 * w).re) hn
        simp only [mul_div_cancel₀ _ (two_ne_zero' ℂ), neg_re, one_re, mul_neg, mul_re, re_ofNat,
          natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero] at h2
        have hint : (-1 : ℤ) = -(2 * (n : ℤ)) := by exact_mod_cast h2
        omega
      have hgG1 : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gamma ((-1 : ℂ) * s + 1 / 2)) 1 := by
        let lin : ℂ → ℂ := fun s ↦ (-1 : ℂ) * s + 1 / 2
        have hd : DifferentiableOn ℂ lin Set.univ := by fun_prop
        have ha_lin : AnalyticAt ℂ lin 1 := hd.analyticAt Filter.univ_mem
        have hGa : AnalyticAt ℂ Complex.Gamma (lin 1) := by
          have hval : lin 1 = (-1 / 2 : ℂ) := by dsimp [lin]; ring
          rw [hval]
          exact Complex.analyticAt_Gamma hne_neg
        exact hGa.comp ha_lin
      have hfun : (fun s : ℂ ↦ Complex.Gammaℝ (1 - 2 * s)) =
          fun s : ℂ ↦ (π : ℂ) ^ (1 * s + -1 / 2) * Complex.Gamma ((-1 : ℂ) * s + 1 / 2) := by
        ext s
        rw [Complex.Gammaℝ_def]
        have h1 : -(1 - 2 * s) / 2 = 1 * s + -1 / 2 := by ring
        have h2 : (1 - 2 * s) / 2 = (-1 : ℂ) * s + 1 / 2 := by ring
        rw [h1, h2]
      refine ⟨hfun ▸ (hgPi1.1.mul hgG1), ?_⟩
      rw [congr_fun hfun 1]
      have hval : (-1 : ℂ) * 1 + 1 / 2 = (-1 / 2 : ℂ) := by ring
      rw [hval]
      exact mul_ne_zero hgPi1.2 (Complex.Gamma_ne_zero hne_neg)
    have hgR1_an : AnalyticAt ℂ gR1 1 := hgA1.1.mul hgGR1.1
    have hgR1_ne : gR1 1 ≠ 0 := mul_ne_zero hgA1.2 hgGR1.2
    have hrhs_eq : RHS = gR1 *
        ((∏ i ∈ Finset.univ, fun s : ℂ ↦ Complex.Gamma ((α i : ℂ) * s + μ i)) * F) := by
      ext s
      simp [RHS, gR1, Finset.prod_apply, mul_assoc]
    rw [hrhs_eq, meromorphicOrderAt_mul_of_ne_zero hgR1_an hgR1_ne]
    have hm_prod : MeromorphicAt
        (∏ i ∈ Finset.univ, fun s : ℂ ↦ Complex.Gamma ((α i : ℂ) * s + μ i)) 1 := by
      have h : ∀ i ∈ (Finset.univ : Finset (Fin k)),
          MeromorphicAt (fun s : ℂ ↦ Complex.Gamma ((α i : ℂ) * s + μ i)) 1 :=
        fun i _ ↦ meromorphicAt_gamma_affine _ _ 1
      exact MeromorphicAt.prod h
    have hm_F1 : MeromorphicAt F 1 := hFm 1 (Set.mem_univ 1)
    rw [meromorphicOrderAt_mul hm_prod hm_F1,
      meromorphicOrderAt_prod (fun i _ ↦ meromorphicAt_gamma_affine _ _ 1)]
    have hsum_nonpos : (∑ i : Fin k, meromorphicOrderAt
        (fun s : ℂ ↦ Complex.Gamma ((α i : ℂ) * s + μ i)) 1) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hαne : (α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα i).ne'
      rw [meromorphicOrderAt_gamma_affine hαne (μ i) 1]
      exact Complex.meromorphicOrderAt_Gamma_nonpos _
    have hF_neg : meromorphicOrderAt F 1 < 0 :=
      hlawkaZeta_meromorphicOrderAt_one_lt_zero r_star hm_F1
        (Filter.Eventually.of_forall fun s hs ↦ hFeq s hs)
    cases hoF : meromorphicOrderAt F 1 with
    | top =>
      rw [hoF] at hF_neg
      exact absurd hF_neg (not_lt.mpr le_top)
    | coe mF =>
      rw [hoF] at hF_neg
      have hmF : mF < 0 := WithTop.coe_lt_coe.mp hF_neg
      cases hoS : ∑ i : Fin k, meromorphicOrderAt
          (fun s : ℂ ↦ Complex.Gamma ((α i : ℂ) * s + μ i)) 1 with
      | top =>
        rw [hoS] at hsum_nonpos
        exact absurd hsum_nonpos (not_le.mpr (WithTop.coe_lt_top 0))
      | coe mS =>
        rw [hoS] at hsum_nonpos
        have hmS : mS ≤ 0 := WithTop.coe_le_coe.mp hsum_nonpos
        rw [← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (by omega)
  have hsum_LHS_1 :
      ∑ j : Fin K, meromorphicOrderAt Complex.Gamma ((β j : ℂ) * (1 - (1 : ℂ)) + ω j) < 0 := by
    rw [← hord_LHS 1 (by simp), hord_eq 1 (by simp)]
    exact hRHS_pole_at_1
  obtain ⟨j₀, -, hj₀_neg⟩ : ∃ j₀ ∈ (Finset.univ : Finset (Fin K)),
      meromorphicOrderAt Complex.Gamma (ω j₀) < 0 := by
    by_contra hall
    push Not at hall
    have hnn : 0 ≤ ∑ j : Fin K,
        meromorphicOrderAt Complex.Gamma ((β j : ℂ) * (1 - (1 : ℂ)) + ω j) := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      simpa using hall j hj
    exact (not_le_of_gt hsum_LHS_1) hnn
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ω j₀ = -(k₀ : ℂ) := by
    by_contra hnone
    push Not at hnone
    rw [Complex.meromorphicOrderAt_Gamma_of_ne_neg_nat hnone] at hj₀_neg
    exact lt_irrefl 0 hj₀_neg
  let S : Set ℝ := {x : ℝ | ∃ m : ℕ, x = ((m : ℝ) - (k₀ : ℝ)) / β j₀ + 1}
  have hS_pole : ∀ x : ℝ, x ∈ S → 1 ≤ x → meromorphicOrderAt RHS (x : ℂ) < 0 := by
    rintro x ⟨m, rfl⟩ hx1
    have hre1 : 1 ≤ (((((m : ℝ) - (k₀ : ℝ)) / β j₀ + 1 : ℝ) : ℂ)).re := by simpa using hx1
    rw [← hord_eq _ hre1, hord_LHS _ hre1]
    have harg_j₀ : (β j₀ : ℂ) * (1 - ((((m : ℝ) - (k₀ : ℝ)) / β j₀ + 1 : ℝ) : ℂ)) + ω j₀ =
        -(m : ℂ) := by
      have hβne : (β j₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hβ j₀).ne'
      rw [hk₀]
      push_cast
      field_simp [hβne]
      ring
    have hj₀_val : meromorphicOrderAt Complex.Gamma
        ((β j₀ : ℂ) * (1 - ((((m : ℝ) - (k₀ : ℝ)) / β j₀ + 1 : ℝ) : ℂ)) + ω j₀) = -1 := by
      rw [harg_j₀, Complex.meromorphicOrderAt_Gamma_neg_nat]
    have hrest_nonpos : ∑ j ∈ Finset.univ.erase j₀,
        meromorphicOrderAt Complex.Gamma
          ((β j : ℂ) * (1 - ((((m : ℝ) - (k₀ : ℝ)) / β j₀ + 1 : ℝ) : ℂ)) + ω j) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ Complex.meromorphicOrderAt_Gamma_nonpos _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀_val]
    cases ho : ∑ j ∈ Finset.univ.erase j₀,
        meromorphicOrderAt Complex.Gamma
          ((β j : ℂ) * (1 - ((((m : ℝ) - (k₀ : ℝ)) / β j₀ + 1 : ℝ) : ℂ)) + ω j) with
    | top =>
      rw [ho] at hrest_nonpos
      exact absurd hrest_nonpos (not_le.mpr (WithTop.coe_lt_top 0))
    | coe mr =>
      rw [ho] at hrest_nonpos
      have hmr : mr ≤ 0 := WithTop.coe_le_coe.mp hrest_nonpos
      change ((-1 : ℤ) : WithTop ℤ) + (mr : WithTop ℤ) < (0 : ℤ)
      rw [← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by omega)
  obtain ⟨σ₀, hσ₀_gt1, hσ₀_nz⟩ := exists_hlawkaZeta_ne_zero_of_re_gt r_star
  let R : ℝ := σ₀ + ∑ i : Fin k, (|(μ i).re| / α i + 1)
  have hσ₀_le_R : σ₀ ≤ R :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ by have := hα i; positivity)
  have h1_lt_R : 1 < R := lt_of_lt_of_le hσ₀_gt1 hσ₀_le_R
  have hRHS_half_int : ∀ x : ℝ, R < x → meromorphicOrderAt RHS (x : ℂ) < 0 →
      ∃ n : ℕ, x = (n : ℝ) + 1 / 2 := by
    intro x hxR hord_neg
    have hx_gt_σ₀ : σ₀ < x := lt_of_le_of_lt hσ₀_le_R hxR
    have hx_gt_1 : 1 < x := lt_trans hσ₀_gt1 hx_gt_σ₀
    have hF_ord0 : meromorphicOrderAt F (x : ℂ) = 0 := by
      have hm_Fx : MeromorphicAt F (x : ℂ) := hFm (x : ℂ) (Set.mem_univ _)
      have hopen : {s : ℂ | 1 < s.re} ∈ 𝓝 (x : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hx_gt_1)
      have hcont_hl : ContinuousAt (hlawkaZeta r_star) (x : ℂ) :=
        continuousAt_hlawkaZeta r_star (by simpa using hx_gt_1)
      have hcont_F : ContinuousAt F (x : ℂ) := by
        refine hcont_hl.congr ?_
        filter_upwards [hopen] with s hs
        exact (hFeq s hs).symm
      have hFx_ne : F (x : ℂ) ≠ 0 := by
        rw [hFeq (x : ℂ) (by simpa using hx_gt_1)]
        exact hσ₀_nz (x : ℂ) (by simpa using hx_gt_σ₀)
      exact meromorphicOrderAt_eq_zero_of_continuousAt_ne_zero hm_Fx hcont_F hFx_ne
    have hprod_ord0 : meromorphicOrderAt
        (∏ i ∈ Finset.univ, fun s : ℂ ↦ Complex.Gamma ((α i : ℂ) * s + μ i)) (x : ℂ) = 0 := by
      rw [meromorphicOrderAt_prod (fun i _ ↦ meromorphicAt_gamma_affine _ _ (x : ℂ))]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hαne : (α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα i).ne'
      rw [meromorphicOrderAt_gamma_affine hαne (μ i) (x : ℂ)]
      refine Complex.meromorphicOrderAt_Gamma_of_ne_neg_nat fun n hn ↦ ?_
      have hre := congr_arg Complex.re hn
      simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re,
        natCast_re] at hre
      have hi_le : |(μ i).re| / α i + 1 ≤ ∑ i' : Fin k, (|(μ i').re| / α i' + 1) :=
        Finset.single_le_sum (f := fun i' : Fin k ↦ |(μ i').re| / α i' + 1)
          (fun i' _ ↦ by have := hα i'; positivity) (Finset.mem_univ i)
      have hx_gt_i : |(μ i).re| / α i < x := by
        have : (0 : ℝ) < σ₀ := lt_trans zero_lt_one hσ₀_gt1
        linarith [hxR, hi_le]
      have hpos_re : 0 < α i * x + (μ i).re := by
        have hmul : |(μ i).re| < α i * x := by
          have h := (div_lt_iff₀ (hα i)).mp hx_gt_i
          linarith
        linarith [neg_abs_le (μ i).re]
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hgAx : AnalyticAt ℂ (fun s : ℂ ↦ A ^ s) (x : ℂ) ∧ A ^ (x : ℂ) ≠ 0 := by
      have h := analyticAt_cpow_affine hA 1 0 (x : ℂ)
      simpa using h
    have hrhs_split : RHS = (fun s : ℂ ↦ A ^ s) *
        ((fun s : ℂ ↦ Complex.Gammaℝ (1 - 2 * s)) *
          ((∏ i ∈ Finset.univ, fun s : ℂ ↦ Complex.Gamma ((α i : ℂ) * s + μ i)) * F)) := by
      ext s
      simp [RHS, Finset.prod_apply, mul_assoc]
    have hGR_fun : (fun s : ℂ ↦ Complex.Gammaℝ (1 - 2 * s)) =
        (fun s : ℂ ↦ (π : ℂ) ^ (1 * s + -1 / 2)) *
          fun s : ℂ ↦ Complex.Gamma ((-1 : ℂ) * s + 1 / 2) := by
      ext s
      rw [Pi.mul_apply, Complex.Gammaℝ_def]
      have h1 : -(1 - 2 * s) / 2 = 1 * s + -1 / 2 := by ring
      have h2 : (1 - 2 * s) / 2 = (-1 : ℂ) * s + 1 / 2 := by ring
      rw [h1, h2]
    have hm_GR : MeromorphicAt (fun s : ℂ ↦ Complex.Gammaℝ (1 - 2 * s)) (x : ℂ) := by
      rw [hGR_fun]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact (analyticAt_cpow_affine hpi 1 (-1 / 2) (x : ℂ)).1.meromorphicAt.mul
        (meromorphicAt_gamma_affine _ _ (x : ℂ))
    have hm_prod : MeromorphicAt
        (∏ i ∈ Finset.univ, fun s : ℂ ↦ Complex.Gamma ((α i : ℂ) * s + μ i)) (x : ℂ) :=
      MeromorphicAt.prod fun i _ ↦ meromorphicAt_gamma_affine _ _ (x : ℂ)
    have hm_Fx : MeromorphicAt F (x : ℂ) := hFm (x : ℂ) (Set.mem_univ _)
    rw [hrhs_split, meromorphicOrderAt_mul_of_ne_zero hgAx.1 hgAx.2,
      meromorphicOrderAt_mul hm_GR (hm_prod.mul hm_Fx),
      meromorphicOrderAt_mul hm_prod hm_Fx, hprod_ord0, hF_ord0, add_zero, add_zero] at hord_neg
    have hGR_ord : meromorphicOrderAt (fun s : ℂ ↦ Complex.Gammaℝ (1 - 2 * s)) (x : ℂ) =
        meromorphicOrderAt Complex.Gamma ((-1 : ℂ) * (x : ℂ) + 1 / 2) := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hgPi := analyticAt_cpow_affine hpi 1 (-1 / 2) (x : ℂ)
      rw [hGR_fun, meromorphicOrderAt_mul_of_ne_zero hgPi.1 hgPi.2,
        meromorphicOrderAt_gamma_affine (by norm_num : (-1 : ℂ) ≠ 0) (1 / 2) (x : ℂ)]
    rw [hGR_ord] at hord_neg
    by_contra hno_n
    push Not at hno_n
    have hne_neg : ∀ n : ℕ, (-1 : ℂ) * (x : ℂ) + 1 / 2 ≠ -(n : ℂ) := by
      intro n hn
      apply hno_n n
      have hre := congr_arg Complex.re hn
      simp only [add_re, mul_re, neg_re, one_re, ofReal_re, neg_im, one_im, ofReal_im, mul_zero,
        sub_zero, one_div, inv_re, re_ofNat, normSq_ofNat, natCast_re] at hre
      linarith
    rw [Complex.meromorphicOrderAt_Gamma_of_ne_neg_nat hne_neg] at hord_neg
    exact lt_irrefl 0 hord_neg
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((R - 1) * β j₀ + (k₀ : ℝ))
  let s₁ : ℝ := ((k₁ : ℝ) - (k₀ : ℝ)) / β j₀ + 1
  have hs₁_gt_R : R < s₁ := by
    dsimp only [s₁]
    have hsub : (R - 1) * β j₀ < (k₁ : ℝ) - (k₀ : ℝ) := by linarith
    have hdiv : R - 1 < ((k₁ : ℝ) - (k₀ : ℝ)) / β j₀ := (lt_div_iff₀ (hβ j₀)).mpr hsub
    linarith
  have hs₁_mem : s₁ ∈ S := ⟨k₁, rfl⟩
  obtain ⟨n₁, hn₁⟩ := hRHS_half_int s₁ hs₁_gt_R
    (hS_pole s₁ hs₁_mem (lt_trans h1_lt_R hs₁_gt_R).le)
  have hmem_half : (1 / 2 : ℝ) + ((n₁ : ℤ) : ℝ) ∈ S := by
    have heq : (1 / 2 : ℝ) + ((n₁ : ℤ) : ℝ) = s₁ := by
      rw [hn₁, Int.cast_natCast]
      ring
    rwa [heq]
  have hinf := exists_infinitely_many_int_of_half_add_int_mem k₀ (hβ j₀) (n₁ : ℤ) hmem_half
  obtain ⟨m, hmS, hm_gt⟩ := hinf.nonempty
  have hm_gt_s₁ : s₁ < (m : ℝ) := by
    have heq : (1 / 2 : ℝ) + ((n₁ : ℤ) : ℝ) = s₁ := by
      rw [hn₁, Int.cast_natCast]
      ring
    rwa [← heq]
  have hm_gt_R : R < (m : ℝ) := lt_trans hs₁_gt_R hm_gt_s₁
  obtain ⟨n₂, hn₂⟩ := hRHS_half_int (m : ℝ) hm_gt_R
    (hS_pole (m : ℝ) hmS (lt_trans h1_lt_R hm_gt_R).le)
  have h2m : (2 * m : ℝ) = (2 * (n₂ : ℤ) + 1 : ℝ) := by
    push_cast
    linarith
  have hparity : 2 * m = 2 * (n₂ : ℤ) + 1 := by exact_mod_cast h2m
  omega

/-- **Theorem 36 (Pointwise corollary)**: no regular functional equation Eq. (12) can hold for
all `s ∈ ℂ` for the centered square. -/
theorem square_no_regular_functional_equation_forall
    (r_star : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {F : ℂ → ℂ} (hFm : MeromorphicOn F Set.univ)
    (hFeq : ∀ s : ℂ, 1 < s.re → F s = hlawkaZeta r_star s)
    {k K : ℕ} (α : Fin k → ℝ) (hα : ∀ i : Fin k, 0 < α i)
    (β : Fin K → ℝ) (hβ : ∀ j : Fin K, 0 < β j)
    (μ : Fin k → ℂ) (ω : Fin K → ℂ) (A B : ℂ) :
    ¬ (∀ s : ℂ, 8 * riemannZeta (2 * s - 1) = regularFEFactor α β μ ω A B s * F (1 - s)) :=
  fun hall ↦ square_no_regular_functional_equation r_star hFm hFeq α hα β hβ μ ω A B
    (Filter.Eventually.of_forall hall)

end NoRegularFunctionalEquation

end Papers.arxiv_1810_00382
