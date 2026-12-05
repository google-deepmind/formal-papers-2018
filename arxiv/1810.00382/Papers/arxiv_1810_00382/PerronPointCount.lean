module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_1810_00382.Basic
public import Papers.arxiv_1810_00382.MellinInversion
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.SetTheory.Cardinal.NatCard

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Montoro, "The Hlawka Zeta Function
   as a Respectable Object", arXiv:1810.00382v1 (2018-09-30), https://arxiv.org/abs/1810.00382v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Motivation via Perron's Formula and the Point-Count Formula

This module formalizes Section 2 ("Motivation for the Definition") of Michael Montoro's
*The Hlawka Zeta Function as a Respectable Object* (`arXiv:1810.00382v1`). We establish the
classical Perron formula and its Mellin transform derivation, prove truncated symmetric Mellin
inversion at both continuity points and discrete jump discontinuities under one-sided Dini
regularity (Lemma 8, converging to `jumpMidpoint`), prove the Mellin transform identity and Perron
formula for generalized $t$-Dirichlet series indexed by discrete positive sequences, and deduce the
Point-Count Formula for the Hlawka zeta function together with two-sided quadratic growth, exact
abscissa of convergence, and formal counterexamples documenting the two discrepancies in the
source's final displayed equation.

## Main declarations

- `Papers.arxiv_1810_00382.dirichletSummatory`,
  `Papers.arxiv_1810_00382.dirichletSummatoryHalf`: sharp and half-weighted classical
  Dirichlet summatory functions, with `perron_classical` and `perron_classical_natCast`.
- `Papers.arxiv_1810_00382.mellinInv_mellin_continuousAt`,
  `Papers.arxiv_1810_00382.tendsto_truncatedMellinInv_mellin`,
  `Papers.arxiv_1810_00382.tendsto_truncatedMellinInv_mellin_dini`,
  `Papers.arxiv_1810_00382.tendsto_truncatedMellinInv_mellin_jumpMidpoint`,
  `Papers.arxiv_1810_00382.tendsto_truncatedMellinInv_mellin_of_eventually_const`: truncated contour
  Mellin inversion at continuity points and at discrete jump discontinuities (Lemma 8).
- `Papers.arxiv_1810_00382.signDiscontinuity`, `Papers.arxiv_1810_00382.jumpMidpoint`:
  discontinuity sign and symmetric midpoint formula at discrete jump discontinuities.
- `Papers.arxiv_1810_00382.tendsto_atTop_of_strictMono_no_accPt`,
  `Papers.arxiv_1810_00382.mellin_tSummatory`,
  `Papers.arxiv_1810_00382.perron_tDirichletSeries`: unboundedness of discrete positive
  sequences, Mellin transform identity, and Perron's formula for $t$-Dirichlet series.
- `Papers.arxiv_1810_00382.card_latticeVec_mem_smul_starDomain`,
  `Papers.arxiv_1810_00382.tSummatory_hlawkaZeta_eq_card`,
  `Papers.arxiv_1810_00382.quadraticGrowth_hlawkaZeta`,
  `Papers.arxiv_1810_00382.summable_tDirichletSeries_hlawkaZeta_iff`: lattice point-count
  identification, quadratic growth, and exact abscissa $\mathrm{Re}(s) > 1$.
- `Papers.arxiv_1810_00382.truncatedPerron_tDirichletSeries_hlawkaZeta_eq`,
  `Papers.arxiv_1810_00382.pointCount_perron_tDirichletSeries`,
  `Papers.arxiv_1810_00382.pointCount_perron_hlawkaZeta`: repaired Point-Count Formula.
- `Papers.arxiv_1810_00382.pointCount_erratum_reversed_contour_ne`,
  `Papers.arxiv_1810_00382.pointCount_erratum_abscissa_not_summable`: explicit unit-circle
  counterexamples for the reversed contour sign and unshifted abscissa in the source formula.

## Source correspondence

- `HlawkaZetaFunction.tex`, Section 2 (lines 223–289):
  - Classical summatory functions and Perron's Formula (lines 226–231):
    `dirichletSummatory`, `dirichletSummatoryHalf`, `perron_classical`, `perron_classical_natCast`.
  - Mellin transform, sign of discontinuity, and Lemma 8 Mellin inversion (lines 234–250):
    `mellinInv_mellin_continuousAt`, `tendsto_truncatedMellinInv_mellin`,
    `tendsto_truncatedMellinInv_mellin_dini`, `tendsto_truncatedMellinInv_mellin_jumpMidpoint`,
    `tendsto_truncatedMellinInv_mellin_of_eventually_const`, `signDiscontinuity`, `jumpMidpoint`,
    `jumpMidpoint_eq_avg`, `jumpMidpoint_dirichletSummatory_natCast`.
  - Mellin proof of classical Perron's formula (lines 251–262):
    `mellinConvergent_dirichletSummatory`, `mellin_dirichletSummatory`,
    `mellin_dirichletSummatory_neg`.
  - $t$-Dirichlet series, Mellin identity, and generalized Perron's formula (lines 265–280):
    `tendsto_atTop_of_strictMono_no_accPt`, `mellin_tSummatory`, `perron_tDirichletSeries`.
  - Point-Count Formula for Hlawka zeta (lines 282–288):
    `card_latticeVec_mem_smul_starDomain`, `tSummatory_hlawkaZeta_eq_card`,
    `quadraticGrowth_hlawkaZeta`, `summable_tDirichletSeries_hlawkaZeta_iff`,
    `truncatedPerron_tDirichletSeries_hlawkaZeta_eq`, `pointCount_perron_tDirichletSeries`,
    `pointCount_perron_hlawkaZeta`.

See `README.md` (`## Formalization Notes`) for the Corollary 11 contour-orientation, abscissa,
origin-exclusion, and Lemma 8 Dini-regularity notes.
-/

@[expose] public section

namespace Papers.arxiv_1810_00382

open Complex Filter MeasureTheory Topology
open scoped Pointwise Real

/-! ### 1. Classical Dirichlet Summatory Functions and Perron's Formula -/

section ClassicalPerron

/-- Sharp classical Dirichlet summatory function `∑_{1 ≤ n ≤ x} a n`. -/
noncomputable def dirichletSummatory (a : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (a n : ℂ)

/-- Definitional unfolding of `dirichletSummatory` as a function of `x`. -/
theorem dirichletSummatory_def (a : ℕ → ℝ) :
    dirichletSummatory a = fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (a n : ℂ) :=
  rfl

/-- Pointwise defining equation of `dirichletSummatory`. -/
theorem dirichletSummatory_apply (a : ℕ → ℝ) (x : ℝ) :
    dirichletSummatory a x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (a n : ℂ) :=
  rfl

/-- Below `1`, the classical Dirichlet summatory function vanishes. -/
theorem dirichletSummatory_eq_zero_of_lt_one (a : ℕ → ℝ) {x : ℝ} (hx : x < 1) :
    dirichletSummatory a x = 0 := by
  have hfloor : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [dirichletSummatory_apply, hfloor]

/-- At a natural number `N`, `dirichletSummatory a N` is the sum over `Finset.Icc 1 N`. -/
theorem dirichletSummatory_natCast (a : ℕ → ℝ) (N : ℕ) :
    dirichletSummatory a (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, (a n : ℂ) := by
  simp [dirichletSummatory_apply]

/-- Identification of `dirichletSummatory` with `LSeries.tSummatory` at frequencies `n + 1`. -/
theorem dirichletSummatory_eq_tSummatory (a : ℕ → ℝ) (x : ℝ) :
    dirichletSummatory a x =
      LSeries.tSummatory (fun n ↦ (a (n + 1) : ℂ)) (fun n : ℕ ↦ (n + 1 : ℝ)) x := by
  rw [dirichletSummatory_apply, LSeries.tSummatory_apply]
  rcases lt_or_ge x 0 with hx | hx
  · have hfloor : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (hx.trans zero_lt_one)
    have hzero : ∀ n : ℕ, (if (n + 1 : ℝ) ≤ x then (a (n + 1) : ℂ) else 0) = 0 := by
      intro n
      exact ite_eq_right (not_le.mpr (lt_of_lt_of_le hx (by positivity)))
    simp [hfloor, hzero]
  · have hsupp : ∀ n ∉ Finset.range ⌊x⌋₊,
        (if (n + 1 : ℝ) ≤ x then (a (n + 1) : ℂ) else 0) = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hgt : x < (n + 1 : ℝ) := by
        have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have hle : (⌊x⌋₊ : ℝ) + 1 ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
        exact hlt.trans_le hle
      exact ite_eq_right (not_le.mpr hgt)
    rw [tsum_eq_sum hsupp]
    have hcongr : ∑ n ∈ Finset.range ⌊x⌋₊, (if (n + 1 : ℝ) ≤ x then (a (n + 1) : ℂ) else 0) =
        ∑ n ∈ Finset.range ⌊x⌋₊, (a (n + 1) : ℂ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      have hle : (n + 1 : ℝ) ≤ x := by
        have h1 : ((n + 1 : ℕ) : ℝ) ≤ ⌊x⌋₊ := Nat.cast_le.mpr hn
        push_cast at h1
        exact h1.trans (Nat.floor_le hx)
      exact ite_eq_left hle
    rw [hcongr]
    refine Finset.sum_nbij' (fun m ↦ m - 1) (fun n ↦ n + 1) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · intro n hn
      rw [Finset.mem_range] at hn
      rw [Finset.mem_Icc]
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      omega
    · intro n _
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm.1
      rw [hsub]

/-- Half-weighted classical Dirichlet summatory function, assigning half weight at positive
integer endpoints. -/
noncomputable def dirichletSummatoryHalf (a : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else (a n : ℂ) * TauCeti.perronStep (x / n)

/-- Definitional unfolding of `dirichletSummatoryHalf` as a function of `x`. -/
theorem dirichletSummatoryHalf_def (a : ℕ → ℝ) :
    dirichletSummatoryHalf a =
      fun x : ℝ ↦ ∑' n : ℕ, if n = 0 then 0 else (a n : ℂ) * TauCeti.perronStep (x / n) :=
  rfl

/-- Pointwise defining equation of `dirichletSummatoryHalf`. -/
theorem dirichletSummatoryHalf_apply (a : ℕ → ℝ) (x : ℝ) :
    dirichletSummatoryHalf a x =
      ∑' n : ℕ, if n = 0 then 0 else (a n : ℂ) * TauCeti.perronStep (x / n) :=
  rfl

/-- Identification of `dirichletSummatoryHalf` with `∑' n, (a n : ℂ) * TauCeti.perronStep (x / n)`,
since the `n = 0` term vanishes. -/
theorem dirichletSummatoryHalf_eq_tsum_mul_perronStep (a : ℕ → ℝ) (x : ℝ) :
    dirichletSummatoryHalf a x = ∑' n : ℕ, (a n : ℂ) * TauCeti.perronStep (x / n) := by
  rw [dirichletSummatoryHalf_apply]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact ite_eq_right hn

/-- Away from positive integers, `dirichletSummatoryHalf` agrees with `dirichletSummatory`. -/
theorem dirichletSummatoryHalf_eq_of_not_nat (a : ℕ → ℝ) {x : ℝ}
    (hx : ∀ n : ℕ, 0 < n → x ≠ n) :
    dirichletSummatoryHalf a x = dirichletSummatory a x := by
  let f : ℕ → ℂ := fun n ↦ if n = 0 then 0 else (a n : ℂ)
  have hhalf : dirichletSummatoryHalf a x = ∑' n : ℕ, f n * TauCeti.perronStep (x / n) := by
    rw [dirichletSummatoryHalf_apply]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    · simp [f, hn]
  have hoff : ∀ n : ℕ, f n ≠ 0 → x ≠ n := by
    intro n hne
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f] at hne
    · exact hx n hn
  rw [hhalf, TauCeti.tsum_mul_perronStep_div f hoff, dirichletSummatory_apply]
  have hfin : Finset.Ico 1 ⌈x⌉₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc, and_congr_right_iff]
    intro hn
    have hn_pos : 0 < n := hn
    constructor
    · intro hlt
      exact Nat.le_floor (Nat.lt_ceil.mp hlt).le
    · intro hle
      have hx0 : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr hn_pos)
        ((Nat.cast_le.mpr hle).trans (Nat.floor_le (by
          by_contra hx_neg
          push Not at hx_neg
          have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (hx_neg.trans zero_lt_one)
          omega)))
      have hcast : (n : ℝ) ≤ x := (Nat.cast_le.mpr hle).trans (Nat.floor_le hx0.le)
      exact Nat.lt_ceil.mpr (lt_of_le_of_ne hcast (hx n hn_pos).symm)
  rw [hfin]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  exact ite_eq_right (by omega)

/-- At a positive integer `N`, `dirichletSummatoryHalf a N` equals
`∑ n ∈ Finset.Ico 1 N, (a n : ℂ) + (a N : ℂ) / 2`. -/
theorem dirichletSummatoryHalf_natCast (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    dirichletSummatoryHalf a (N : ℝ) =
      (∑ n ∈ Finset.Ico 1 N, (a n : ℂ)) + (a N : ℂ) / 2 := by
  rw [dirichletSummatoryHalf_eq_tsum_mul_perronStep,
    TauCeti.tsum_mul_perronStep_natCast hN (fun n ↦ (a n : ℂ))]

/-- Classical Perron formula: if the Dirichlet series of `a` converges for `c < s.re` and
`max 0 c < σ`, then for every `x > 0` the truncated Perron integral converges to
`dirichletSummatoryHalf a x`. -/
theorem perron_classical (a : ℕ → ℝ) {c σ x : ℝ}
    (hsum : ∀ s : ℂ, c < s.re → LSeriesSummable (fun n ↦ (a n : ℂ)) s)
    (hσ : max 0 c < σ) (hx : 0 < x) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * π : ℝ) : ℂ)⁻¹ *
          ∫ τ in (-T)..T,
            LSeries (fun n ↦ (a n : ℂ)) ((σ : ℂ) + τ * I) *
              ((x : ℂ) ^ ((σ : ℂ) + τ * I) / ((σ : ℂ) + τ * I)))
      atTop (𝓝 (dirichletSummatoryHalf a x)) := by
  have hσ_pos : 0 < σ := (le_max_left 0 c).trans_lt hσ
  have hσ_c : c < ((σ : ℂ)).re := by simpa using (le_max_right 0 c).trans_lt hσ
  have hL : LSeriesSummable (fun n ↦ (a n : ℂ)) (σ : ℂ) := hsum (σ : ℂ) hσ_c
  rw [dirichletSummatoryHalf_eq_tsum_mul_perronStep]
  simpa only [← TauCeti.perronIntegrand_def] using
    TauCeti.tendsto_truncatedPerron_LSeries hx hσ_pos hL

/-- Classical Perron formula at a positive integer endpoint `x = N`. -/
theorem perron_classical_natCast (a : ℕ → ℝ) {c σ : ℝ} {N : ℕ}
    (hsum : ∀ s : ℂ, c < s.re → LSeriesSummable (fun n ↦ (a n : ℂ)) s)
    (hσ : max 0 c < σ) (hN : 0 < N) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * π : ℝ) : ℂ)⁻¹ *
          ∫ τ in (-T)..T,
            LSeries (fun n ↦ (a n : ℂ)) ((σ : ℂ) + τ * I) *
              (((N : ℝ) : ℂ) ^ ((σ : ℂ) + τ * I) / ((σ : ℂ) + τ * I)))
      atTop (𝓝 ((∑ n ∈ Finset.Ico 1 N, (a n : ℂ)) + (a N : ℂ) / 2)) := by
  rw [← dirichletSummatoryHalf_natCast a hN]
  exact perron_classical a hsum hσ (Nat.cast_pos.mpr hN)

end ClassicalPerron

/-! ### 2. Jump Midpoint and Mellin Inversion for Classical Summatory Functions -/

section MellinInversionAndJumps

/-- The jump midpoint of the real classical summatory function at a positive integer `N` recovers
the half-weighted summatory value `(dirichletSummatoryHalf a N).re`. -/
theorem jumpMidpoint_dirichletSummatory_natCast (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    jumpMidpoint (fun x : ℝ ↦ (dirichletSummatory a x).re) (N : ℝ) =
      (dirichletSummatoryHalf a (N : ℝ)).re := by
  have hdir_re : ∀ x : ℝ, (dirichletSummatory a x).re = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n := by
    intro x
    rw [dirichletSummatory_apply]
    simp
  have hlm : Tendsto (fun x : ℝ ↦ (dirichletSummatory a x).re) (𝓝[<] (N : ℝ))
      (𝓝 (∑ n ∈ Finset.Ico 1 N, a n)) := by
    refine tendsto_const_nhds.congr' ?_
    have hIoo : Set.Ioo ((N - 1 : ℕ) : ℝ) (N : ℝ) ∈ 𝓝[<] (N : ℝ) :=
      Ioo_mem_nhdsLT (by exact_mod_cast Nat.sub_lt hN zero_lt_one)
    filter_upwards [hIoo] with x hx
    have hx_nn : 0 ≤ x := (Nat.cast_nonneg (N - 1)).trans hx.1.le
    have hfloor : ⌊x⌋₊ = N - 1 := by
      rw [Nat.floor_eq_iff hx_nn]
      have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
      refine ⟨hx.1.le, ?_⟩
      exact_mod_cast hsucc.symm ▸ hx.2
    rw [hdir_re, hfloor]
    have hico : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hico]
  have hlp : Tendsto (fun x : ℝ ↦ (dirichletSummatory a x).re) (𝓝[>] (N : ℝ))
      (𝓝 (∑ n ∈ Finset.Icc 1 N, a n)) := by
    refine tendsto_const_nhds.congr' ?_
    have hIoo : Set.Ioo (N : ℝ) ((N + 1 : ℕ) : ℝ) ∈ 𝓝[>] (N : ℝ) :=
      Ioo_mem_nhdsGT (by exact_mod_cast Nat.lt_succ_self N)
    filter_upwards [hIoo] with x hx
    have hx_nn : 0 ≤ x := (Nat.cast_nonneg N).trans hx.1.le
    have hfloor : ⌊x⌋₊ = N := by
      rw [Nat.floor_eq_iff hx_nn]
      exact ⟨hx.1.le, by exact_mod_cast hx.2⟩
    rw [hdir_re, hfloor]
  have hval : (dirichletSummatory a (N : ℝ)).re = ∑ n ∈ Finset.Icc 1 N, a n := by
    rw [dirichletSummatory_natCast]
    simp
  rw [jumpMidpoint_eq_avg hlm hlp (Or.inr hval), dirichletSummatoryHalf_natCast a hN]
  have hsplit : ∑ n ∈ Finset.Icc 1 N, a n = (∑ n ∈ Finset.Ico 1 N, a n) + a N := by
    have hico : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
    rw [hico, Finset.sum_Ico_succ_top hN]
  rw [hsplit]
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re]
  have hsum_re : (∑ n ∈ Finset.Ico 1 N, (a n : ℂ)).re = ∑ n ∈ Finset.Ico 1 N, a n := by
    simp
  rw [hsum_re]
  ring

/-- Direct application of Lemma 8 (`tendsto_truncatedMellinInv_mellin_of_eventually_const`) to the
classical summatory function `dirichletSummatory a` at any jump point `N > 0`: the truncated
symmetric Mellin inversion integral converges to `dirichletSummatoryHalf a N`. -/
theorem tendsto_truncatedMellinInv_mellin_dirichletSummatory_natCast (a : ℕ → ℝ) {σ : ℝ} {N : ℕ}
    (hN : 0 < N) (hconv : MellinConvergent (dirichletSummatory a) σ) :
    Tendsto
      (fun T : ℝ ↦
        (2 * π : ℂ)⁻¹ *
          ∫ τ in (-T)..T,
            mellin (dirichletSummatory a) ((σ : ℂ) + τ * I) *
              ((N : ℝ) : ℂ) ^ (-((σ : ℂ) + τ * I)))
      atTop (𝓝 (dirichletSummatoryHalf a (N : ℝ))) := by
  have hlm : ∀ h ∈ Set.Ioc (0 : ℝ) (1 / 2),
      dirichletSummatory a ((N : ℝ) - h) = ∑ n ∈ Finset.Ico 1 N, (a n : ℂ) := by
    intro h hh
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hfloor : ⌊(N : ℝ) - h⌋₊ = N - 1 := by
      rw [Nat.floor_eq_iff (by linarith [hh.2])]
      refine ⟨by rw [Nat.cast_sub hN, Nat.cast_one]; linarith [hh.2], ?_⟩
      rw [Nat.cast_sub hN, Nat.cast_one]
      linarith [hh.1]
    have hico : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [dirichletSummatory_apply, hfloor, hico]
  have hlp : ∀ h ∈ Set.Ioc (0 : ℝ) (1 / 2),
      dirichletSummatory a ((N : ℝ) + h) = ∑ n ∈ Finset.Icc 1 N, (a n : ℂ) := by
    intro h hh
    have hfloor : ⌊(N : ℝ) + h⌋₊ = N := by
      rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) N, hh.1])]
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    rw [dirichletSummatory_apply, hfloor]
  have havg : ((∑ n ∈ Finset.Ico 1 N, (a n : ℂ)) + ∑ n ∈ Finset.Icc 1 N, (a n : ℂ)) / 2 =
      dirichletSummatoryHalf a (N : ℝ) := by
    rw [dirichletSummatoryHalf_natCast a hN]
    have hsplit : ∑ n ∈ Finset.Icc 1 N, (a n : ℂ) = (∑ n ∈ Finset.Ico 1 N, (a n : ℂ)) + a N := by
      change ∑ n ∈ Finset.Ico 1 (N + 1), (a n : ℂ) = _
      rw [Finset.sum_Ico_succ_top hN]
    rw [hsplit]; ring
  rw [← havg]
  exact tendsto_truncatedMellinInv_mellin_of_eventually_const (Nat.cast_pos.mpr hN) (by norm_num)
    hconv hlm hlp

end MellinInversionAndJumps

/-! ### 3. Generalized $t$-Dirichlet Series, Mellin Identity, and Perron's Formula -/

section TDirichletMellinAndPerron

/-- A strictly increasing positive sequence `t : ℕ → ℝ` whose range has no accumulation point
in `[0, ∞)` tends to `+∞`. -/
theorem tendsto_atTop_of_strictMono_no_accPt {t : ℕ → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0)
    (hacc : ∀ x ∈ Set.Ici (0 : ℝ), ¬ AccPt x (𝓟 (Set.range t))) :
    Tendsto t atTop atTop := by
  have hrange0 : Set.range t ⊆ Set.Ici (0 : ℝ) := by
    rintro _ ⟨n, rfl⟩
    exact (lt_of_lt_of_le ht0 (ht.monotone (Nat.zero_le n))).le
  rw [tendsto_atTop_atTop]
  intro B
  have hfin_range : (Set.range t ∩ Set.Iic B).Finite :=
    Real.finite_inter_Iic_of_no_accPt_Ici hrange0 hacc B
  have hfin : {n : ℕ | t n ≤ B}.Finite := by
    have hpre : t ⁻¹' (Set.range t ∩ Set.Iic B) = {n : ℕ | t n ≤ B} := by
      ext n
      simp
    rw [← hpre]
    exact hfin_range.preimage ht.injective.injOn
  let N : ℕ := hfin.toFinset.sup id + 1
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hlt.le
  have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
  omega

private theorem mellin_tSummatory_of_tendsto {b : ℕ → ℂ} {t : ℕ → ℝ}
    (ht : StrictMono t) (ht0 : 0 < t 0) (ht_top : Tendsto t atTop atTop)
    {s : ℂ} (hs : 0 < s.re) (hsum : Summable fun n : ℕ ↦ ‖b n * (t n : ℂ) ^ (-s)‖) :
    MellinConvergent (LSeries.tSummatory b t) (-s) ∧
      mellin (LSeries.tSummatory b t) (-s) = LSeries.tDirichletSeries b t s / s := by
  have htn : ∀ n : ℕ, 0 < t n := fun n ↦ lt_of_lt_of_le ht0 (ht.monotone (Nat.zero_le n))
  let F : ℕ → ℝ → ℂ := fun n x ↦ if t n ≤ x then (x : ℂ) ^ (-s - 1) * b n else 0
  have hF_ind : ∀ n : ℕ, F n = (Set.Ici (t n)).indicator fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * b n := by
    intro n
    ext x
    simp [F, Set.indicator]
  have hsupp_x : ∀ x : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → F n x = 0 ∧
      (if t n ≤ x then b n else 0) = 0 := by
    intro x
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp ht_top) (x + 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hgt : x < t n := lt_of_lt_of_le (lt_add_one x) (hN n hn)
    exact ⟨ite_eq_right (not_le.mpr hgt), ite_eq_right (not_le.mpr hgt)⟩
  have hsum_x : ∀ x : ℝ, Summable fun n : ℕ ↦ F n x := by
    intro x
    obtain ⟨N, hN⟩ := hsupp_x x
    exact summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦
      (hN n (not_lt.mp (Finset.mem_range.not.mp hn))).1
  have htsum_eq : ∀ x : ℝ, (x : ℂ) ^ (-s - 1) * LSeries.tSummatory b t x = ∑' n : ℕ, F n x := by
    intro x
    obtain ⟨N, hN⟩ := hsupp_x x
    have hsum_b : Summable fun n : ℕ ↦ if t n ≤ x then b n else 0 :=
      summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦
        (hN n (not_lt.mp (Finset.mem_range.not.mp hn))).2
    rw [LSeries.tSummatory_apply, ← hsum_b.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    by_cases hle : t n ≤ x <;> simp [F, hle]
  have hF_meas : ∀ n : ℕ,
      AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro n
    rw [hF_ind n]
    have hcont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * b n) (Set.Ioi (0 : ℝ)) := by
      refine ContinuousOn.mul (fun x hx ↦ ?_) continuousOn_const
      exact (Complex.continuousAt_ofReal_cpow_const x (-s - 1)
        (Or.inr (Set.mem_Ioi.mp hx).ne')).continuousWithinAt
    exact (hcont.aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ici
  have hF_tsum_meas :
      AEStronglyMeasurable (fun x : ℝ ↦ ∑' n : ℕ, F n x)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ hF_meas n) ?_
    filter_upwards with x
    exact (hsum_x x).hasSum.tendsto_sum_nat
  have hs_lt : (-s - 1 : ℂ).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi (0 : ℝ)) := by
    intro n
    rw [hF_ind n, integrableOn_indicator_iff (measurableSet_Ici (a := t n)).nullMeasurableSet]
    have hinter : Set.Ici (t n) ∩ Set.Ioi (0 : ℝ) = Set.Ici (t n) :=
      Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr (htn n))
    rw [hinter]
    have hint_ioi : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * b n) (Set.Ioi (t n)) :=
      (integrableOn_Ioi_cpow_of_lt hs_lt (htn n)).mul_const (b n)
    exact hint_ioi.congr_set_ae (Ioi_ae_eq_Ici (a := t n)).symm
  have hF_integral : ∀ n : ℕ,
      ∫ x in Set.Ioi (0 : ℝ), F n x = b n * (t n : ℂ) ^ (-s) / s := by
    intro n
    rw [hF_ind n, setIntegral_indicator measurableSet_Ici]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici (t n) = Set.Ici (t n) :=
      Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr (htn n))
    rw [hinter, integral_Ici_eq_integral_Ioi, MeasureTheory.integral_mul_const,
      integral_Ioi_cpow_of_lt hs_lt (htn n)]
    have hadd : (-s - 1 : ℂ) + 1 = -s := by ring
    rw [hadd]
    have hs0 : s ≠ 0 := fun h ↦ hs.ne' (by simp [h])
    field_simp [hs0]
  have hF_norm_integral : ∀ n : ℕ,
      ∫ x in Set.Ioi (0 : ℝ), ‖F n x‖ = ‖b n * (t n : ℂ) ^ (-s)‖ / s.re := by
    intro n
    have hnorm_ind : (fun x : ℝ ↦ ‖F n x‖) =
        (Set.Ici (t n)).indicator fun x : ℝ ↦ x ^ (-s.re - 1) * ‖b n‖ := by
      ext x
      by_cases hx : t n ≤ x
      · have hx0 : 0 < x := (htn n).trans_le hx
        simp only [F, hx, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ici.mpr hx),
          norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        rfl
      · simp [F, hx, Set.indicator_of_notMem]
    rw [hnorm_ind, setIntegral_indicator measurableSet_Ici]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici (t n) = Set.Ici (t n) :=
      Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr (htn n))
    rw [hinter, integral_Ici_eq_integral_Ioi, MeasureTheory.integral_mul_const,
      integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) (htn n)]
    have hnorm_term : ‖b n * (t n : ℂ) ^ (-s)‖ = ‖b n‖ * (t n) ^ (-s.re) := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (htn n)]
      simp
    rw [hnorm_term]
    have h1 : -(t n) ^ (-s.re - 1 + 1) / (-s.re - 1 + 1) = (t n) ^ (-s.re) / s.re := by
      have hadd : -s.re - 1 + 1 = -s.re := by ring
      rw [hadd]
      field_simp [hs.ne']
    rw [h1]
    ring
  have hF_sum_norm : Summable fun n : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), ‖F n x‖ := by
    simpa [hF_norm_integral] using hsum.div_const s.re
  have hconv : MellinConvergent (LSeries.tSummatory b t) (-s) := by
    rw [MellinConvergent]
    have hfun : (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) • LSeries.tSummatory b t x) =
        fun x : ℝ ↦ ∑' n : ℕ, F n x := by
      ext x
      rw [smul_eq_mul, htsum_eq x]
    rw [hfun]
    refine ⟨hF_tsum_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hle_pt : ∀ x : ℝ, ‖∑' n : ℕ, F n x‖ₑ ≤ ∑' n : ℕ, ‖F n x‖ₑ := by
      intro x
      obtain ⟨N, hN⟩ := hsupp_x x
      rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦
        (hN n (not_lt.mp (Finset.mem_range.not.mp hn))).1]
      calc ‖∑ n ∈ Finset.range N, F n x‖ₑ
          ≤ ∑ n ∈ Finset.range N, ‖F n x‖ₑ := eNorm_sum_le _ _
        _ ≤ ∑' n : ℕ, ‖F n x‖ₑ := sum_le_tsum _
    have hlin_sum : ∫⁻ x in Set.Ioi (0 : ℝ), ∑' n : ℕ, ‖F n x‖ₑ =
        ∑' n : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ‖F n x‖ₑ :=
      lintegral_tsum fun n ↦ (hF_meas n).eNorm
    have hlin_eq : ∀ n : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ‖F n x‖ₑ =
        ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), ‖F n x‖) := by
      intro n
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun x ↦ ‖F n x‖ :=
        .of_forall fun _ ↦ norm_nonneg _
      have hlin := ofReal_integral_eq_lintegral_ofReal (hF_int n).norm hnn
      simpa [ofReal_norm] using hlin.symm
    calc ∫⁻ x in Set.Ioi (0 : ℝ), ‖∑' n : ℕ, F n x‖ₑ
        ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ∑' n : ℕ, ‖F n x‖ₑ := lintegral_mono hle_pt
      _ = ∑' n : ℕ, ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), ‖F n x‖) := by
          rw [hlin_sum]
          exact tsum_congr hlin_eq
      _ = ENNReal.ofReal (∑' n : ℕ, ∫ x in Set.Ioi (0 : ℝ), ‖F n x‖) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            hF_sum_norm).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨hconv, ?_⟩
  rw [mellin]
  have hfun : (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) • LSeries.tSummatory b t x) =
      fun x : ℝ ↦ ∑' n : ℕ, F n x := by
    ext x
    rw [smul_eq_mul, htsum_eq x]
  rw [hfun, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm]
  simp_rw [hF_integral, tsum_div_const, LSeries.tDirichletSeries_apply]

/-- Mellin transform of `dirichletSummatory a` under single-point `LSeriesSummable` at `s` with
`0 < s.re`. -/
theorem mellin_dirichletSummatory_of_lSeriesSummable (a : ℕ → ℝ) {s : ℂ} (hs : 0 < s.re)
    (hsum : LSeriesSummable (fun n ↦ (a n : ℂ)) s) :
    MellinConvergent (dirichletSummatory a) (-s) ∧
      mellin (dirichletSummatory a) (-s) = LSeries (fun n ↦ (a n : ℂ)) s / s := by
  let b : ℕ → ℂ := fun n ↦ (a (n + 1) : ℂ)
  let t : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)
  have ht : StrictMono t := fun m n hmn ↦ by
    dsimp only [t]
    exact_mod_cast Nat.succ_lt_succ hmn
  have ht0 : 0 < t 0 := by norm_num [t]
  have ht_top : Tendsto t atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil (max B 0), fun n hn ↦ ?_⟩
    have h1 : B ≤ (Nat.ceil (max B 0) : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
    have h2 : (Nat.ceil (max B 0) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    dsimp only [t]
    linarith
  have hsum_b : Summable fun n : ℕ ↦ ‖b n * (t n : ℂ) ^ (-s)‖ := by
    have hnorm := (summable_norm_iff.mpr hsum).comp_injective Nat.succ_injective
    refine hnorm.congr fun n ↦ ?_
    simp [b, t, Complex.cpow_neg, div_eq_mul_inv]
  have hmain := mellin_tSummatory_of_tendsto ht ht0 ht_top hs hsum_b
  have hdir_fun : dirichletSummatory a = LSeries.tSummatory b t := by
    ext x
    exact dirichletSummatory_eq_tSummatory a x
  have hL : LSeries (fun n ↦ (a n : ℂ)) s = LSeries.tDirichletSeries b t s := by
    rw [LSeries, LSeries.tDirichletSeries_apply, hsum.tsum_eq_zero_add]
    simp only [LSeries.term_zero, zero_add]
    refine tsum_congr fun n ↦ ?_
    simp [b, t, Complex.cpow_neg, div_eq_mul_inv]
  rwa [← hdir_fun, ← hL] at hmain

/-- Mellin convergence of `dirichletSummatory a` at `-s` for `max 0 c < s.re`. -/
theorem mellinConvergent_dirichletSummatory (a : ℕ → ℝ) {c : ℝ}
    (hsum : ∀ s : ℂ, c < s.re → LSeriesSummable (fun n ↦ (a n : ℂ)) s)
    {s : ℂ} (hs : max 0 c < s.re) :
    MellinConvergent (dirichletSummatory a) (-s) :=
  (mellin_dirichletSummatory_of_lSeriesSummable a ((le_max_left 0 c).trans_lt hs)
    (hsum s ((le_max_right 0 c).trans_lt hs))).1

/-- Mellin transform identity for `dirichletSummatory a` at `-s` when `max 0 c < s.re`. -/
theorem mellin_dirichletSummatory (a : ℕ → ℝ) {c : ℝ}
    (hsum : ∀ s : ℂ, c < s.re → LSeriesSummable (fun n ↦ (a n : ℂ)) s)
    {s : ℂ} (hs : max 0 c < s.re) :
    mellin (dirichletSummatory a) (-s) = LSeries (fun n ↦ (a n : ℂ)) s / s :=
  (mellin_dirichletSummatory_of_lSeriesSummable a ((le_max_left 0 c).trans_lt hs)
    (hsum s ((le_max_right 0 c).trans_lt hs))).2

/-- Equivalent Mellin transform identity for `dirichletSummatory a` at `w` with
`w.re < -max 0 c`. -/
theorem mellin_dirichletSummatory_neg (a : ℕ → ℝ) {c : ℝ}
    (hsum : ∀ s : ℂ, c < s.re → LSeriesSummable (fun n ↦ (a n : ℂ)) s)
    {w : ℂ} (hw : w.re < -max 0 c) :
    MellinConvergent (dirichletSummatory a) w ∧
      mellin (dirichletSummatory a) w = (-1 / w) * LSeries (fun n ↦ (a n : ℂ)) (-w) := by
  have hneg : max 0 c < (-w).re := by
    rw [Complex.neg_re]
    linarith
  have hmain := mellin_dirichletSummatory_of_lSeriesSummable a ((le_max_left 0 c).trans_lt hneg)
    (hsum (-w) ((le_max_right 0 c).trans_lt hneg))
  rw [neg_neg] at hmain
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  ring

/-- Mellin transform identity for the sharp summatory function of a generalized $t$-Dirichlet
series with discrete positive frequencies. -/
theorem mellin_tSummatory {t : ℕ → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0)
    (hacc : ∀ x ∈ Set.Ici (0 : ℝ), ¬ AccPt x (𝓟 (Set.range t)))
    (a : ℝ → ℝ) {c : ℝ}
    (hsum : ∀ s : ℂ, c < s.re → Summable fun n : ℕ ↦ ‖(a (t n) : ℂ) * (t n : ℂ) ^ (-s)‖)
    {s : ℂ} (hs : max 0 c < s.re) :
    MellinConvergent (LSeries.tSummatory (fun n ↦ (a (t n) : ℂ)) t) (-s) ∧
      mellin (LSeries.tSummatory (fun n ↦ (a (t n) : ℂ)) t) (-s) =
        LSeries.tDirichletSeries (fun n ↦ (a (t n) : ℂ)) t s / s :=
  mellin_tSummatory_of_tendsto ht ht0 (tendsto_atTop_of_strictMono_no_accPt ht ht0 hacc)
    ((le_max_left 0 c).trans_lt hs) (hsum s ((le_max_right 0 c).trans_lt hs))

/-- Perron's formula for generalized $t$-Dirichlet series with discrete positive frequencies. -/
theorem perron_tDirichletSeries {t : ℕ → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0)
    (hacc : ∀ x ∈ Set.Ici (0 : ℝ), ¬ AccPt x (𝓟 (Set.range t)))
    (a : ℝ → ℝ) {c σ x : ℝ}
    (hsum : ∀ s : ℂ, c < s.re → Summable fun n : ℕ ↦ ‖(a (t n) : ℂ) * (t n : ℂ) ^ (-s)‖)
    (hσ : max 0 c < σ) (hx : 0 < x) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * π : ℝ) : ℂ)⁻¹ *
          ∫ τ in (-T)..T,
            LSeries.tDirichletSeries (fun n ↦ (a (t n) : ℂ)) t ((σ : ℂ) + τ * I) *
              ((x : ℂ) ^ ((σ : ℂ) + τ * I) / ((σ : ℂ) + τ * I)))
      atTop (𝓝 (LSeries.tSummatoryHalf (fun n ↦ (a (t n) : ℂ)) t x)) := by
  have htn : ∀ n : ℕ, 0 < t n := fun n ↦ lt_of_lt_of_le ht0 (ht.monotone (Nat.zero_le n))
  have ht_top := tendsto_atTop_of_strictMono_no_accPt ht ht0 hacc
  have hσ_pos : 0 < σ := (le_max_left 0 c).trans_lt hσ
  have hσ_c : c < ((σ : ℂ)).re := by simpa using (le_max_right 0 c).trans_lt hσ
  have hsum_σ : Summable fun n : ℕ ↦ ‖(a (t n) : ℂ)‖ * (t n) ^ (-σ) := by
    refine (hsum (σ : ℂ) hσ_c).congr fun n ↦ ?_
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (htn n)]
    simp
  exact LSeries.tendsto_truncatedPerron_tDirichletSeries ht ht0 ht_top hσ_pos hsum_σ hx

end TDirichletMellinAndPerron

/-! ### 4. Hlawka Zeta Point-Count Formula, Quadratic Growth, and Errata Witnesses -/

section HlawkaPointCount

private theorem finite_latticeVec_mem_smul_starDomain (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    {p : ℤ × ℤ | latticeVec p ∈ x • starDomain r}.Finite := by
  obtain ⟨_, M, _, _, hbd⟩ := exists_pos_bounds_starRadius r
  refine (finite_latticeVec_norm_le (x * M)).subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp ⊢
  rw [mem_smul_starDomain_iff r hx] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (hbd _).2 hx.le)

private theorem finite_nonzero_latticeVec_mem_smul_starDomain
    (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {x : ℝ} (hx : 0 < x) :
    {p : ℤ × ℤ | p ≠ 0 ∧ latticeVec p ∈ x • starDomain r}.Finite :=
  (finite_latticeVec_mem_smul_starDomain r hx).subset fun _ hp ↦ hp.2

private theorem card_nonzero_latticeVec_mem_smul_starDomain_eq_sum
    (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {x : ℝ} (hx : 0 < x) {N : ℕ}
    (hN : ∀ k : ℕ, N ≤ k → x < tSeq r k) :
    Nat.card {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} =
      ∑ k ∈ (Finset.range N).filter (fun k ↦ tSeq r k ≤ x), aSeq r k := by
  classical
  let K : Finset ℕ := (Finset.range N).filter (fun k ↦ tSeq r k ≤ x)
  have heq : {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} ≃
      Σ k : K, boundaryLatticeFinset r (tSeq r k.1) := by
    let idx : {p : ℤ × ℤ // p ≠ 0} → ℕ := fun p ↦
      (Real.orderIsoNatOfNoAccPtIci (rayParamRange_subset_Ici r) (infinite_rayParamRange r)
        (no_accPt_rayParamRange r)).symm ⟨rayParam r p.1, ⟨p, rfl⟩⟩
    have hidx : ∀ p : {p : ℤ × ℤ // p ≠ 0}, tSeq r (idx p) = rayParam r p.1 := by
      intro p
      let e := Real.orderIsoNatOfNoAccPtIci (rayParamRange_subset_Ici r)
        (infinite_rayParamRange r) (no_accPt_rayParamRange r)
      have he : e (idx p) = ⟨rayParam r p.1, ⟨p, rfl⟩⟩ := e.apply_symm_apply _
      exact congrArg Subtype.val he
    let toFun : {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} →
        Σ k : K, boundaryLatticeFinset r (tSeq r k.1) := fun q ↦
      let p0 : {p : ℤ × ℤ // p ≠ 0} := ⟨q.1, q.2.1⟩
      have hray_le : rayParam r q.1 ≤ x :=
        (latticeVec_mem_smul_starDomain_iff r q.2.1 hx).mp q.2.2
      have hk_le : tSeq r (idx p0) ≤ x := by
        rw [hidx p0]
        exact hray_le
      have hk_lt : idx p0 < N := by
        by_contra hge
        rw [not_lt] at hge
        linarith [hN (idx p0) hge]
      have hk_mem : idx p0 ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk_le⟩
      have hp_mem : q.1 ∈ boundaryLatticeFinset r (tSeq r (idx p0)) :=
        (mem_boundaryLatticeFinset_iff_rayParam_eq r (tSeq_pos r (idx p0))).mpr
          ⟨q.2.1, (hidx p0).symm⟩
      ⟨⟨idx p0, hk_mem⟩, ⟨q.1, hp_mem⟩⟩
    let invFun : (Σ k : K, boundaryLatticeFinset r (tSeq r k.1)) →
        {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} := fun z ↦
      have hp_bd := (mem_boundaryLatticeFinset_iff_rayParam_eq r (tSeq_pos r z.1.1)).mp z.2.2
      have hk_le : tSeq r z.1.1 ≤ x := (Finset.mem_filter.mp z.1.2).2
      have hmem : latticeVec z.2.1 ∈ x • starDomain r :=
        (latticeVec_mem_smul_starDomain_iff r hp_bd.1 hx).mpr (hp_bd.2.le.trans hk_le)
      ⟨z.2.1, hp_bd.1, hmem⟩
    refine
      { toFun := toFun
        invFun := invFun
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun z ↦ ?_ }
    rcases z with ⟨⟨k, hk⟩, ⟨p, hp⟩⟩
    have hp_bd := (mem_boundaryLatticeFinset_iff_rayParam_eq r (tSeq_pos r k)).mp hp
    have hk_eq : idx ⟨p, hp_bd.1⟩ = k := (tSeq_strictMono r).injective
      ((hidx ⟨p, hp_bd.1⟩).trans hp_bd.2)
    refine Sigma.ext (Subtype.ext hk_eq) ?_
    exact (Subtype.heq_iff_coe_eq fun q ↦ by dsimp only [toFun, invFun]; rw [hk_eq]).mpr rfl
  have : Finite {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} :=
    (finite_nonzero_latticeVec_mem_smul_starDomain r hx).to_subtype
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [Finset.univ_eq_attach,
    Finset.sum_attach K (fun k ↦ (boundaryLatticeFinset r (tSeq r k)).card)]
  exact Finset.sum_congr rfl fun k _ ↦ (aSeq_apply r k).symm

/-- Including `(0, 0)`, the number of integer lattice points in `x • starDomain r` is one more
than the number of nonzero lattice points in `x • starDomain r` for every `x > 0`. -/
theorem card_latticeVec_mem_smul_starDomain (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {x : ℝ}
    (hx : 0 < x) :
    Nat.card {p : ℤ × ℤ // latticeVec p ∈ x • starDomain r} =
      Nat.card {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} + 1 := by
  have hzero : latticeVec (0 : ℤ × ℤ) ∈ x • starDomain r := by
    rw [latticeVec_zero, mem_smul_starDomain_iff r hx, norm_zero]
    exact mul_nonneg hx.le (r _).2.le
  have heq : {p : ℤ × ℤ // latticeVec p ∈ x • starDomain r} ≃
      Option {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} :=
    { toFun := fun p ↦ if hp : p.1 = 0 then none else some ⟨p.1, hp, p.2⟩
      invFun := fun o ↦ match o with
        | none => ⟨0, hzero⟩
        | some q => ⟨q.1, q.2.2⟩
      left_inv := fun p ↦ by
        dsimp only
        by_cases hp : p.1 = 0
        · rw [dite_eq_left hp]
          exact Subtype.ext hp.symm
        · rw [dite_eq_right hp]
      right_inv := fun o ↦ by
        rcases o with _ | ⟨p, hp, hmem⟩
        · simp
        · simp [hp] }
  have : Finite {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} :=
    (finite_nonzero_latticeVec_mem_smul_starDomain r hx).to_subtype
  rw [Nat.card_congr heq, Finite.card_option]

/-- For `x > 0`, the sharp summatory function of the Hlawka $t$-Dirichlet series equals the
number of nonzero integer lattice points in `x • starDomain r`. -/
theorem tSummatory_hlawkaZeta_eq_card (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {x : ℝ}
    (hx : 0 < x) :
    LSeries.tSummatory (fun k ↦ (aSeq r k : ℂ)) (tSeq r) x =
      ((Nat.card {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} : ℝ) : ℂ) := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_tSeq_atTop r)) (x + 1)
  have hN' : ∀ k : ℕ, N ≤ k → x < tSeq r k := fun k hk ↦ lt_of_lt_of_le (lt_add_one x) (hN k hk)
  rw [LSeries.tSummatory_eq_sum_filter _ hN',
    card_nonzero_latticeVec_mem_smul_starDomain_eq_sum r hx hN']
  simp

/-- Variant of `tSummatory_hlawkaZeta_eq_card` counting all lattice points in `x • starDomain r`,
including `(0, 0)`. -/
theorem tSummatory_hlawkaZeta_eq_card_sub_one (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {x : ℝ}
    (hx : 0 < x) :
    LSeries.tSummatory (fun k ↦ (aSeq r k : ℂ)) (tSeq r) x =
      (Nat.card {p : ℤ × ℤ // latticeVec p ∈ x • starDomain r} : ℂ) - 1 := by
  rw [tSummatory_hlawkaZeta_eq_card r hx, card_latticeVec_mem_smul_starDomain r hx]
  push_cast
  ring

private theorem card_nonzero_latticeVec_eq_tsum_real (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    (∑' k : ℕ, if tSeq r k ≤ x then (aSeq r k : ℝ) else 0) =
      (Nat.card {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} : ℝ) := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_tSeq_atTop r)) (x + 1)
  have hN' : ∀ k : ℕ, N ≤ k → x < tSeq r k := fun k hk ↦ lt_of_lt_of_le (lt_add_one x) (hN k hk)
  rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦
      ite_eq_right (not_le.mpr (hN' k (not_lt.mp (Finset.mem_range.not.mp hk)))),
    ← Finset.sum_filter, card_nonzero_latticeVec_mem_smul_starDomain_eq_sum r hx hN']
  simp

/-- Two-sided quadratic growth of the nonzero lattice-point count in `x • starDomain r`, via
inscribed and circumscribed coordinate squares. -/
theorem quadraticGrowth_hlawkaZeta (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    ∃ c₁ c₂ X₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        c₁ * x ^ 2 ≤ (∑' k : ℕ, if tSeq r k ≤ x then (aSeq r k : ℝ) else 0) ∧
          (∑' k : ℕ, if tSeq r k ≤ x then (aSeq r k : ℝ) else 0) ≤ c₂ * x ^ 2 := by
  obtain ⟨m, M, hm_pos, hM_pos, hbd⟩ := exists_pos_bounds_starRadius r
  refine ⟨m ^ 2 / 2, 9 * M ^ 2, max (Real.sqrt 2 / m) (1 / M), by positivity, by positivity,
    by positivity, fun x hx ↦ ?_⟩
  have hx_m : Real.sqrt 2 / m ≤ x := (le_max_left _ _).trans hx
  have hx_M : 1 / M ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  rw [card_nonzero_latticeVec_eq_tsum_real r hx_pos]
  have : Finite {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} :=
    (finite_nonzero_latticeVec_mem_smul_starDomain r hx_pos).to_subtype
  constructor
  · let R : ℝ := x * m / Real.sqrt 2
    have hR1 : 1 ≤ R := by
      have h1 : Real.sqrt 2 ≤ x * m := (div_le_iff₀ hm_pos).mp hx_m
      exact (one_le_div (Real.sqrt_pos.mpr zero_lt_two)).mpr h1
    let N : ℕ := ⌊R⌋₊
    have hN1 : 1 ≤ N := (Nat.one_le_floor_iff R).mpr hR1
    have hNR : (N : ℝ) ≤ R := Nat.floor_le (zero_le_one.trans hR1)
    have hR_lt : R < (N : ℝ) + 1 := Nat.lt_floor_add_one R
    have hR_lt2 : R < 2 * (N : ℝ) := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let S : Finset (ℤ × ℤ) := (I ×ˢ I).erase (0, 0)
    have hzero_I : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hzero_II : ((0 : ℤ), (0 : ℤ)) ∈ I ×ˢ I := Finset.mem_product.mpr ⟨hzero_I, hzero_I⟩
    have hS_sub : ∀ p ∈ S, p ≠ 0 ∧ latticeVec p ∈ x • starDomain r := by
      intro p hp
      rw [Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      refine ⟨hp.1, ?_⟩
      rw [mem_smul_starDomain_iff r hx_pos]
      have hp1 : |(p.1 : ℝ)| ≤ (N : ℝ) := by
        rw [abs_le]
        exact ⟨by exact_mod_cast hp.2.1.1, by exact_mod_cast hp.2.1.2⟩
      have hp2 : |(p.2 : ℝ)| ≤ (N : ℝ) := by
        rw [abs_le]
        exact ⟨by exact_mod_cast hp.2.2.1, by exact_mod_cast hp.2.2.2⟩
      have hsq1 : (p.1 : ℝ) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (p.1 : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hp1.trans hNR) 2
      have hsq2 : (p.2 : ℝ) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (p.2 : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hp2.trans hNR) 2
      have hnorm_sq : ‖latticeVec p‖ ^ 2 ≤ (x * m) ^ 2 := by
        rw [norm_latticeVec_sq]
        have h2R : 2 * R ^ 2 = (x * m) ^ 2 := by
          dsimp only [R]
          rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
          ring
        linarith
      have hnorm_le : ‖latticeVec p‖ ≤ x * m :=
        le_of_sq_le_sq hnorm_sq (mul_nonneg hx_pos.le hm_pos.le)
      exact hnorm_le.trans (mul_le_mul_of_nonneg_left (hbd _).1 hx_pos.le)
    have hcard_le : S.card ≤ Nat.card {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} := by
      let f : S → {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} :=
        fun p ↦ ⟨p.1, hS_sub p.1 p.2⟩
      have hf : Function.Injective f := fun p q hpq ↦
        Subtype.ext (congrArg (Subtype.val :
          {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} → ℤ × ℤ) hpq)
      simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using
        Nat.card_le_card_of_injective f hf
    have hI_card : I.card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    have hS_card : S.card = (2 * N + 1) ^ 2 - 1 := by
      rw [Finset.card_erase_of_mem hzero_II, Finset.card_product, hI_card, sq]
    have hS_ge : 4 * (N : ℝ) ^ 2 ≤ (S.card : ℝ) := by
      have hnat : 4 * N ^ 2 ≤ S.card := by
        rw [hS_card]
        have h4 : 4 * N ^ 2 + 1 ≤ (2 * N + 1) ^ 2 := by nlinarith
        omega
      exact_mod_cast hnat
    have hR_sq : m ^ 2 / 2 * x ^ 2 = R ^ 2 := by
      dsimp only [R]
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    have hN_ge : R ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
      have h1 : R ^ 2 ≤ (2 * (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (zero_le_one.trans hR1) hR_lt2.le 2
      linarith
    have hcard_real : (S.card : ℝ) ≤
        (Nat.card {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  · let K : ℕ := ⌊x * M⌋₊
    have hxM1 : 1 ≤ x * M := (div_le_iff₀ hM_pos).mp hx_M
    have hKxM : (K : ℝ) ≤ x * M := Nat.floor_le (zero_le_one.trans hxM1)
    let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    have hsub : ∀ p : {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r}, p.1 ∈ I ×ˢ I := by
      intro p
      have hmem := (mem_smul_starDomain_iff r hx_pos).mp p.2.2
      have hnorm : ‖latticeVec p.1‖ ≤ x * M :=
        hmem.trans (mul_le_mul_of_nonneg_left (hbd _).2 hx_pos.le)
      have hsq : (p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 ≤ (x * M) ^ 2 := by
        rw [← norm_latticeVec_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hp1 : |(p.1.1 : ℝ)| ≤ x * M := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (zero_le_one.trans hxM1)]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p.1.2 : ℝ)])
      have hp2 : |(p.1.2 : ℝ)| ≤ x * M := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (zero_le_one.trans hxM1)]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p.1.1 : ℝ)])
      have hk1 : p.1.1.natAbs ≤ K := Nat.le_floor (by simpa [Int.cast_abs] using hp1)
      have hk2 : p.1.2.natAbs ≤ K := Nat.le_floor (by simpa [Int.cast_abs] using hp2)
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      constructor <;> constructor <;> omega
    have hcard_le : Nat.card {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} ≤
        (I ×ˢ I).card := by
      let f : {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} → (I ×ˢ I) :=
        fun p ↦ ⟨p.1, hsub p⟩
      have hf : Function.Injective f := fun p q hpq ↦
        Subtype.ext (congrArg (Subtype.val : ↥(I ×ˢ I) → ℤ × ℤ) hpq)
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
        Nat.card_le_card_of_injective f hf
    have hI_card : I.card = 2 * K + 1 := by
      rw [Int.card_Icc]
      omega
    have hII_card : ((I ×ˢ I).card : ℝ) = (2 * (K : ℝ) + 1) ^ 2 := by
      rw [Finset.card_product, hI_card, ← sq]
      push_cast
      ring
    have hle_xM : (2 * (K : ℝ) + 1) ^ 2 ≤ (3 * (x * M)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hcard_real : (Nat.card {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} : ℝ) ≤
        ((I ×ˢ I).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith [show (3 * (x * M)) ^ 2 = 9 * M ^ 2 * x ^ 2 by ring]

/-- Exact abscissa of absolute convergence of the Hlawka $t$-Dirichlet series:
`∑' k, aSeq r k * (tSeq r k) ^ (-2 * s)` is summable if and only if `1 < s.re`. -/
theorem summable_tDirichletSeries_hlawkaZeta_iff (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (s : ℂ) :
    Summable (fun k : ℕ ↦ (aSeq r k : ℂ) * ((tSeq r k : ℝ) : ℂ) ^ (-(2 * s))) ↔ 1 < s.re := by
  obtain ⟨c₁, c₂, X₀, hc₁, hc₂, hX₀, hgrowth⟩ := quadraticGrowth_hlawkaZeta r
  have ha_nn : ∀ k : ℕ, 0 ≤ (aSeq r k : ℝ) := fun k ↦ Nat.cast_nonneg _
  have hiff := LSeries.summable_tDirichletSeries_two_mul_iff (tSeq_strictMono r)
    (tSeq_pos r 0) (tendsto_tSeq_atTop r) ha_nn hc₁ hc₂ hX₀ hgrowth s
  simpa only [Complex.ofReal_natCast, neg_mul] using hiff

/-- Divergence of the unshifted $t$-Dirichlet series `∑ aSeq r k * (tSeq r k) ^ (-s)` whenever
`s.re ≤ 2`. -/
theorem not_summable_tDirichletSeries_hlawkaZeta_of_re_le_two
    (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {s : ℂ} (hs : s.re ≤ 2) :
    ¬ Summable fun k : ℕ ↦ (aSeq r k : ℂ) * ((tSeq r k : ℝ) : ℂ) ^ (-s) := by
  have hs2 : ¬ (1 : ℝ) < (s / 2).re := by
    simp only [Complex.div_ofNat_re]
    linarith
  have hiff := summable_tDirichletSeries_hlawkaZeta_iff r (s / 2)
  have h2 : -(2 * (s / 2)) = -s := by ring
  simpa only [h2, hs2, iff_false] using hiff

/-- Change of variables `τ = 2 * u` identifying the truncated Perron integral of the Hlawka
$t$-Dirichlet series on `[-2 * T, 2 * T]` along `Re = 2 * σ` with the truncated Perron integral of
`hlawkaZeta r` on `[-T, T]` along `Re = σ`. -/
theorem truncatedPerron_tDirichletSeries_hlawkaZeta_eq (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {σ : ℝ} (hσ : 1 < σ) (x T : ℝ) :
    ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ τ in (-2 * T)..(2 * T),
          LSeries.tDirichletSeries (fun k ↦ (aSeq r k : ℂ)) (tSeq r) ((2 * σ : ℝ) + τ * I) *
            ((x : ℂ) ^ ((2 * σ : ℝ) + τ * I) / ((2 * σ : ℝ) + τ * I)) =
      ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ u in (-T)..T,
          hlawkaZeta r ((σ : ℂ) + u * I) *
            ((x : ℂ) ^ (2 * ((σ : ℂ) + u * I)) / ((σ : ℂ) + u * I)) := by
  let f : ℝ → ℂ := fun τ ↦
    LSeries.tDirichletSeries (fun k ↦ (aSeq r k : ℂ)) (tSeq r) (((2 * σ : ℝ) : ℂ) + τ * I) *
      ((x : ℂ) ^ (((2 * σ : ℝ) : ℂ) + τ * I) / (((2 * σ : ℝ) : ℂ) + τ * I))
  have hcomp : ∫ τ in (-2 * T)..(2 * T), f τ =
      (2 : ℝ) • ∫ u in (-T)..T, f (2 * u) := by
    have h := intervalIntegral.smul_integral_comp_mul_left f (2 : ℝ) (a := -T) (b := T)
    rw [show (2 : ℝ) * -T = -2 * T by ring] at h
    exact h.symm
  have hcongr : (2 : ℝ) • ∫ u in (-T)..T, f (2 * u) =
      ∫ u in (-T)..T,
        hlawkaZeta r ((σ : ℂ) + u * I) *
          ((x : ℂ) ^ (2 * ((σ : ℂ) + u * I)) / ((σ : ℂ) + u * I)) := by
    rw [Complex.real_smul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hz : (((2 * σ : ℝ) : ℂ) + ((2 * u : ℝ) : ℂ) * I) = 2 * ((σ : ℂ) + u * I) := by
      push_cast
      ring
    have hre : 1 < ((σ : ℂ) + u * I).re := by simpa using hσ
    have hzeta := hlawkaZeta_eq_tDirichletSeries r hre
    dsimp only [f]
    rw [hz, ← hzeta]
    have hne : ((σ : ℂ) + u * I) ≠ 0 := by
      intro h0
      have hre0 : ((σ : ℂ) + u * I).re = 0 := by rw [h0]; simp
      linarith
    field_simp [hne]
    rw [Complex.ofReal_ofNat]
    ring
  dsimp only [f] at hcomp hcongr
  rw [hcomp, hcongr]

/-- Repaired Point-Count Formula in $t$-Dirichlet form: for `1 < σ` and `0 < x`, the truncated
Perron integral at abscissa `2 * σ` converges to `LSeries.tSummatoryHalf`. -/
theorem pointCount_perron_tDirichletSeries (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * π : ℝ) : ℂ)⁻¹ *
          ∫ τ in (-T)..T,
            LSeries.tDirichletSeries (fun k ↦ (aSeq r k : ℂ)) (tSeq r) ((2 * σ : ℝ) + τ * I) *
              ((x : ℂ) ^ ((2 * σ : ℝ) + τ * I) / ((2 * σ : ℝ) + τ * I)))
      atTop (𝓝 (LSeries.tSummatoryHalf (fun k ↦ (aSeq r k : ℂ)) (tSeq r) x)) := by
  have hσ2 : 0 < 2 * σ := by linarith
  have hsum : Summable fun k : ℕ ↦ ‖(aSeq r k : ℂ)‖ * (tSeq r k) ^ (-(2 * σ)) := by
    have h0 := summable_norm_tDirichletSeries_hlawkaZeta r (s := (σ : ℂ)) (by simpa using hσ)
    refine h0.congr fun k ↦ ?_
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (tSeq_pos r k)]
    simp
  exact LSeries.tendsto_truncatedPerron_tDirichletSeries (tSeq_strictMono r) (tSeq_pos r 0)
    (tendsto_tSeq_atTop r) hσ2 hsum hx

/-- Repaired Point-Count Formula for the Hlawka zeta function: for `1 < σ` and `0 < x`, the
upward truncated Perron integral of
`hlawkaZeta r (σ + u * I) * (x ^ (2 * (σ + u * I)) / (σ + u * I))` converges to
`LSeries.tSummatoryHalf (fun k ↦ (aSeq r k : ℂ)) (tSeq r) x`. -/
theorem pointCount_perron_hlawkaZeta (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * π : ℝ) : ℂ)⁻¹ *
          ∫ u in (-T)..T,
            hlawkaZeta r ((σ : ℂ) + u * I) *
              ((x : ℂ) ^ (2 * ((σ : ℂ) + u * I)) / ((σ : ℂ) + u * I)))
      atTop (𝓝 (LSeries.tSummatoryHalf (fun k ↦ (aSeq r k : ℂ)) (tSeq r) x)) := by
  have hlim := (pointCount_perron_tDirichletSeries r hσ hx).comp
    (tendsto_id.const_mul_atTop zero_lt_two)
  refine hlim.congr fun T ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rw [show -(2 * T) = -2 * T by ring]
  exact truncatedPerron_tDirichletSeries_hlawkaZeta_eq r hσ x T

/-- Repaired Point-Count Formula away from `rayParamRange r`: the truncated Perron integral of
`hlawkaZeta r` converges to the exact nonzero lattice-point count in `x • starDomain r`. -/
theorem pointCount_perron_hlawkaZeta_of_notMem_rayParamRange
    (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x)
    (hxrange : x ∉ rayParamRange r) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * π : ℝ) : ℂ)⁻¹ *
          ∫ u in (-T)..T,
            hlawkaZeta r ((σ : ℂ) + u * I) *
              ((x : ℂ) ^ (2 * ((σ : ℂ) + u * I)) / ((σ : ℂ) + u * I)))
      atTop (𝓝 (Nat.card {p : ℤ × ℤ // p ≠ 0 ∧ latticeVec p ∈ x • starDomain r} : ℂ)) := by
  have hx' : x ∉ Set.range (tSeq r) := by rwa [range_tSeq r]
  have hhalf := LSeries.tSummatoryHalf_eq_tSummatory_of_notMem_range
    (fun k ↦ (aSeq r k : ℂ)) hx'
  rw [tSummatory_hlawkaZeta_eq_card r hx, Complex.ofReal_natCast] at hhalf
  rw [← hhalf]
  exact pointCount_perron_hlawkaZeta r hσ hx

/-- Exact half-weighted point count at `x = 1` for the unit disk (`4 / 2 = 2`). -/
theorem tSummatoryHalf_unitCircleRadius_one :
    LSeries.tSummatoryHalf (fun k ↦ (aSeq unitCircleRadius k : ℂ))
      (tSeq unitCircleRadius) 1 = 2 := by
  rw [LSeries.tSummatoryHalf_apply, tsum_eq_single (0 : ℕ)]
  · rw [tSeq_unitCircleRadius_zero, aSeq_unitCircleRadius_zero]
    norm_num
  · intro k hk
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hlt : 1 < tSeq unitCircleRadius k := by
      rw [← tSeq_unitCircleRadius_zero]
      exact tSeq_strictMono unitCircleRadius hk_pos
    rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_right hlt.ne']

/-- Reversed contour sign counterexample: for `unitCircleRadius`, `x = 1`, and `σ = 3 / 2`, the
reversed integral `∫ u in T..(-T), ...` converges to `-2 ≠ 2`, whereas the half-weighted count
is `2`. -/
theorem pointCount_erratum_reversed_contour_ne :
    let σ : ℝ := 3 / 2
    LSeries.tSummatoryHalf (fun k ↦ (aSeq unitCircleRadius k : ℂ))
        (tSeq unitCircleRadius) 1 = 2 ∧
      Tendsto
        (fun T : ℝ ↦
          ((2 * π : ℝ) : ℂ)⁻¹ *
            ∫ u in T..(-T),
              hlawkaZeta unitCircleRadius ((σ : ℂ) + u * I) *
                ((1 : ℂ) ^ (2 * ((σ : ℂ) + u * I)) / ((σ : ℂ) + u * I)))
        atTop (𝓝 (-2)) ∧
      (-2 : ℂ) ≠ 2 ∧
      ¬ Tendsto
          (fun T : ℝ ↦
            ((2 * π : ℝ) : ℂ)⁻¹ *
              ∫ u in T..(-T),
                hlawkaZeta unitCircleRadius ((σ : ℂ) + u * I) *
                  ((1 : ℂ) ^ (2 * ((σ : ℂ) + u * I)) / ((σ : ℂ) + u * I)))
          atTop
          (𝓝 (LSeries.tSummatoryHalf (fun k ↦ (aSeq unitCircleRadius k : ℂ))
            (tSeq unitCircleRadius) 1)) := by
  dsimp only
  have hpos := pointCount_perron_hlawkaZeta unitCircleRadius (x := 1)
    (by norm_num : (1 : ℝ) < 3 / 2) zero_lt_one
  rw [tSummatoryHalf_unitCircleRadius_one] at hpos
  have hrev : Tendsto
      (fun T : ℝ ↦
        ((2 * π : ℝ) : ℂ)⁻¹ *
          ∫ u in T..(-T),
            hlawkaZeta unitCircleRadius (((3 / 2 : ℝ) : ℂ) + u * I) *
              ((1 : ℂ) ^ (2 * (((3 / 2 : ℝ) : ℂ) + u * I)) / (((3 / 2 : ℝ) : ℂ) + u * I)))
      atTop (𝓝 (-2)) := by
    refine hpos.neg.congr fun T ↦ ?_
    rw [intervalIntegral.integral_symm (-T) T, mul_neg]
    simp only [Complex.ofReal_one]
  have hne : (-2 : ℂ) ≠ 2 := by norm_num
  refine ⟨tSummatoryHalf_unitCircleRadius_one, hrev, hne, fun hlim ↦ ?_⟩
  rw [tSummatoryHalf_unitCircleRadius_one] at hlim
  exact hne (tendsto_nhds_unique hrev hlim)

/-- Unshifted abscissa divergence counterexample: for `unitCircleRadius` at `s = 3 / 2`
(`1 < Re s`), the unshifted $t$-Dirichlet series `∑ a_k t_k ^ (-(3 / 2))` fails to be summable. -/
theorem pointCount_erratum_abscissa_not_summable :
    ¬ Summable fun k : ℕ ↦
      (aSeq unitCircleRadius k : ℂ) * ((tSeq unitCircleRadius k : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) :=
  not_summable_tDirichletSeries_hlawkaZeta_of_re_le_two unitCircleRadius (by norm_num)

end HlawkaPointCount

end Papers.arxiv_1810_00382
