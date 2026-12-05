module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Sh. Ilyasov, N. F. Valeev, "On an
   inverse spectral problem and a generalized Sturm's nodal theorem for nonlinear boundary value
   problems", arXiv:1809.00229, https://arxiv.org/abs/1809.00229. Original paper copyright (c)
   2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SturmLiouville.PruferCore
public import Papers.arxiv_1809_00229.Defs

import PaperLib.Analysis.SturmLiouville.Perturbation
import PaperLib.Analysis.SturmLiouville.PruferComparison

/-!
# Nodal Nonexistence for Nonlinear Separated-Boundary Problems

Formalization of the nonlinear Sturm nodal nonexistence results for `(NP_1)` and `(NP_{-1})`
on `(0, π)` under separated boundary conditions `u(0) cos α + u'(0) sin α = 0`,
`u(π) cos α + u'(π) sin α = 0`, using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_1809_00229.lem1_i`: nonexistence of nonzero weak solutions to `(NP_1)` with at
  most `k - 1` interior zeros when `λ ≥ λ_k(q₀)`.
* `Papers.arxiv_1809_00229.lem1_ii`: nonexistence of nonzero weak solutions to `(NP_{-1})` with
  at least `k - 1` interior zeros when `λ ≤ λ_k(q₀)`.
* `Papers.arxiv_1809_00229.lem1`: combined nodal nonexistence theorem.

## Source correspondence

* `main.tex` (, L209-217 and L363-386).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1809_00229

private def pruferInitAngle (α : ℝ) : ℝ :=
  (Int.ceil (α / Real.pi) : ℝ) * Real.pi - α

private lemma pruferInitAngle_mem (α : ℝ) : pruferInitAngle α ∈ Set.Ico 0 Real.pi := by
  have h1 := (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil (α / Real.pi))
  have h2 : (Int.ceil (α / Real.pi) : ℝ) * Real.pi < α + Real.pi := by
    have hlt := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (α / Real.pi)) Real.pi_pos
    rw [add_mul, div_mul_cancel₀ _ Real.pi_pos.ne', one_mul] at hlt
    exact hlt
  dsimp only [pruferInitAngle]
  exact ⟨by linarith, by linarith⟩

private def pruferEndRem (α : ℝ) : ℝ :=
  ((Int.floor (α / Real.pi) + 1 : ℤ) : ℝ) * Real.pi - α

private lemma pruferEndRem_mem (α : ℝ) : pruferEndRem α ∈ Set.Ioc 0 Real.pi := by
  have h1 : ((Int.floor (α / Real.pi) + 1 : ℤ) : ℝ) - 1 ≤ α / Real.pi := by
    push_cast
    linarith [Int.floor_le (α / Real.pi)]
  have h2 : α / Real.pi < ((Int.floor (α / Real.pi) + 1 : ℤ) : ℝ) := by
    push_cast
    exact Int.lt_floor_add_one (α / Real.pi)
  dsimp only [pruferEndRem]
  exact ⟨by linarith [(div_lt_iff₀ Real.pi_pos).mp h2],
    by linarith [(le_div_iff₀ Real.pi_pos).mp h1]⟩

private lemma exists_sign_pruferAngle_of_bc (α : ℝ) {q : ℝ → ℝ} {μ : ℝ} {v v' : ℝ → ℝ}
    (hsol : SturmLiouville.IsSlOdeSolOn q μ v v' 0 Real.pi)
    (hne_pt : ∃ x₀ ∈ Set.Icc (0 : ℝ) Real.pi, v x₀ ≠ 0)
    (hbc0 : v 0 * Real.cos α + v' 0 * Real.sin α = 0)
    (hbcPi : v Real.pi * Real.cos α + v' Real.pi * Real.sin α = 0) :
    ∃ w w' : ℝ → ℝ, ∃ m : ℕ,
      SturmLiouville.IsSlOdeSolOn q μ w w' 0 Real.pi ∧
      (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, w t ^ 2 + w' t ^ 2 ≠ 0) ∧
      w' 0 = SturmLiouville.pruferRadius w w' 0 * Real.cos (pruferInitAngle α) ∧
      w 0 = SturmLiouville.pruferRadius w w' 0 * Real.sin (pruferInitAngle α) ∧
      SturmLiouville.pruferAngle q μ w w' 0 (pruferInitAngle α) Real.pi =
        (m : ℝ) * Real.pi + pruferEndRem α ∧
      SturmLiouville.HasExactRoots v 0 Real.pi m := by
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hne_pt
  have hx₀_sq : v x₀ ^ 2 + v' x₀ ^ 2 ≠ 0 := fun h0 ↦
    hx₀_ne (by nlinarith [sq_nonneg (v x₀), sq_nonneg (v' x₀)])
  have hne_v : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, v t ^ 2 + v' t ^ 2 ≠ 0 :=
    SturmLiouville.sq_add_sq_ne_zero_of_isSlOdeSolOn Real.pi_pos.le hsol hx₀_mem hx₀_sq
  let α₀ : ℝ := pruferInitAngle α
  let kα : ℤ := Int.ceil (α / Real.pi)
  have hα_eq : α = (kα : ℝ) * Real.pi - α₀ := by
    dsimp only [α₀, pruferInitAngle, kα]
    ring
  have hcos_α : Real.cos α = Real.cos ((kα : ℝ) * Real.pi) * Real.cos α₀ := by
    rw [hα_eq, Real.cos_sub, Real.sin_int_mul_pi, zero_mul, add_zero]
  have hsin_α : Real.sin α = -Real.cos ((kα : ℝ) * Real.pi) * Real.sin α₀ := by
    rw [hα_eq, Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub]
    ring
  have hcos_kα_ne : Real.cos ((kα : ℝ) * Real.pi) ≠ 0 := fun h0 ↦ by
    have hsq := Real.sin_sq_add_cos_sq ((kα : ℝ) * Real.pi)
    rw [Real.sin_int_mul_pi, h0] at hsq
    norm_num at hsq
  let A₀ : ℝ := v' 0 * Real.sin α₀ - v 0 * Real.cos α₀
  let ρ₀ : ℝ := v' 0 * Real.cos α₀ + v 0 * Real.sin α₀
  have hA₀_prod : v 0 * Real.cos α + v' 0 * Real.sin α =
      -Real.cos ((kα : ℝ) * Real.pi) * A₀ := by
    rw [hcos_α, hsin_α]
    dsimp only [A₀]
    ring
  have hA₀ : A₀ = 0 := by
    rw [hbc0] at hA₀_prod
    exact (mul_eq_zero.mp hA₀_prod.symm).resolve_left (neg_ne_zero.mpr hcos_kα_ne)
  let r₀ : ℝ := SturmLiouville.pruferRadius v v' 0
  have hr₀_pos : 0 < r₀ :=
    SturmLiouville.pruferRadius_pos (hne_v 0 (left_mem_Icc.mpr Real.pi_pos.le))
  have hρ₀_sq : ρ₀ ^ 2 = r₀ ^ 2 := by
    dsimp only [r₀]
    rw [SturmLiouville.pruferRadius_apply, Real.sq_sqrt (by positivity)]
    calc ρ₀ ^ 2 = ρ₀ ^ 2 + A₀ ^ 2 := by rw [hA₀]; ring
      _ = (v 0 ^ 2 + v' 0 ^ 2) * (Real.cos α₀ ^ 2 + Real.sin α₀ ^ 2) := by
          dsimp only [ρ₀, A₀]; ring
      _ = v 0 ^ 2 + v' 0 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  let s : ℝ := if 0 ≤ ρ₀ then 1 else -1
  have hs_sq : s ^ 2 = 1 := by
    dsimp only [s]
    split_ifs <;> norm_num
  have hs_ne : s ≠ 0 := by
    dsimp only [s]
    split_ifs <;> norm_num
  have hsρ₀ : s * ρ₀ = r₀ := by
    dsimp only [s]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hρ₀_sq with hpos | hneg <;> split_ifs <;> linarith
  let w : ℝ → ℝ := fun t ↦ s * v t
  let w' : ℝ → ℝ := fun t ↦ s * v' t
  have hw_sol : SturmLiouville.IsSlOdeSolOn q μ w w' 0 Real.pi := hsol.const_mul s
  have hw_ne : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, w t ^ 2 + w' t ^ 2 ≠ 0 := fun t ht ↦ by
    dsimp only [w, w']
    rw [show (s * v t) ^ 2 + (s * v' t) ^ 2 = s ^ 2 * (v t ^ 2 + v' t ^ 2) by ring,
      hs_sq, one_mul]
    exact hne_v t ht
  have hr_w0 : SturmLiouville.pruferRadius w w' 0 = r₀ := by
    dsimp only [r₀]
    simp only [SturmLiouville.pruferRadius_apply, w, w']
    rw [show (s * v 0) ^ 2 + (s * v' 0) ^ 2 = v 0 ^ 2 + v' 0 ^ 2 by
      linear_combination (v 0 ^ 2 + v' 0 ^ 2) * hs_sq]
  have hw'_0 : w' 0 = SturmLiouville.pruferRadius w w' 0 * Real.cos α₀ := by
    rw [hr_w0, ← hsρ₀]
    calc w' 0 = (s * v' 0) * (Real.cos α₀ ^ 2 + Real.sin α₀ ^ 2) := by
          dsimp only [w']; rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = s * ρ₀ * Real.cos α₀ + s * A₀ * Real.sin α₀ := by dsimp only [ρ₀, A₀]; ring
      _ = s * ρ₀ * Real.cos α₀ := by rw [hA₀, mul_zero, zero_mul, add_zero]
  have hw_0 : w 0 = SturmLiouville.pruferRadius w w' 0 * Real.sin α₀ := by
    rw [hr_w0, ← hsρ₀]
    calc w 0 = (s * v 0) * (Real.cos α₀ ^ 2 + Real.sin α₀ ^ 2) := by
          dsimp only [w]; rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = s * ρ₀ * Real.sin α₀ - s * A₀ * Real.cos α₀ := by dsimp only [ρ₀, A₀]; ring
      _ = s * ρ₀ * Real.sin α₀ := by rw [hA₀, mul_zero, zero_mul, sub_zero]
  let θ : ℝ → ℝ := SturmLiouville.pruferAngle q μ w w' 0 α₀
  obtain ⟨hw'Pi, hwPi, _⟩ := SturmLiouville.pruferAngle_polar_eq Real.pi_pos.le hw_sol hw_ne
    hw'_0 hw_0 Real.pi (right_mem_Icc.mpr Real.pi_pos.le)
  let β₀ : ℝ := pruferEndRem α
  let kβ : ℤ := Int.floor (α / Real.pi) + 1
  have hβ_eq : α = (kβ : ℝ) * Real.pi - β₀ := by
    dsimp only [β₀, pruferEndRem, kβ]
    ring
  have hcos_β : Real.cos α = Real.cos ((kβ : ℝ) * Real.pi) * Real.cos β₀ := by
    rw [hβ_eq, Real.cos_sub, Real.sin_int_mul_pi, zero_mul, add_zero]
  have hsin_β : Real.sin α = -Real.cos ((kβ : ℝ) * Real.pi) * Real.sin β₀ := by
    rw [hβ_eq, Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub]
    ring
  have hcos_kβ_ne : Real.cos ((kβ : ℝ) * Real.pi) ≠ 0 := fun h0 ↦ by
    have hsq := Real.sin_sq_add_cos_sq ((kβ : ℝ) * Real.pi)
    rw [Real.sin_int_mul_pi, h0] at hsq
    norm_num at hsq
  have hw_bcPi : w Real.pi * Real.cos α + w' Real.pi * Real.sin α = 0 := by
    dsimp only [w, w']
    linear_combination s * hbcPi
  have hprodPi : w Real.pi * Real.cos α + w' Real.pi * Real.sin α =
      SturmLiouville.pruferRadius w w' Real.pi * Real.cos ((kβ : ℝ) * Real.pi) *
        Real.sin (θ Real.pi - β₀) := by
    rw [hwPi, hw'Pi, hcos_β, hsin_β, Real.sin_sub (θ Real.pi) β₀]
    change SturmLiouville.pruferRadius w w' Real.pi * Real.sin (θ Real.pi) *
        (Real.cos ((kβ : ℝ) * Real.pi) * Real.cos β₀) +
      SturmLiouville.pruferRadius w w' Real.pi * Real.cos (θ Real.pi) *
        (-Real.cos ((kβ : ℝ) * Real.pi) * Real.sin β₀) = _
    ring
  have hrPi_pos : 0 < SturmLiouville.pruferRadius w w' Real.pi :=
    SturmLiouville.pruferRadius_pos (hw_ne Real.pi (right_mem_Icc.mpr Real.pi_pos.le))
  have hsin_end : Real.sin (θ Real.pi - β₀) = 0 := by
    rw [hw_bcPi] at hprodPi
    exact ((mul_eq_zero.mp hprodPi.symm).resolve_left
      (mul_ne_zero hrPi_pos.ne' hcos_kβ_ne))
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_end
  have hθ_pos : 0 < θ Real.pi := by
    have hθ_cont := SturmLiouville.continuousOn_pruferAngle (θ₀ := α₀) Real.pi_pos.le hw_sol hw_ne
    have hθ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, Real.sin (θ t) = 0 →
        HasDerivWithinAt θ 1 (Set.Icc (0 : ℝ) Real.pi) t := fun t ht hsin ↦
      SturmLiouville.hasDerivWithinAt_pruferAngle_of_sin_eq_zero Real.pi_pos hw_sol hw_ne
        hw'_0 hw_0 ht hsin
    have ha0 : (0 : ℤ) * Real.pi ≤ θ 0 := by
      rw [Int.cast_zero, zero_mul]
      change 0 ≤ SturmLiouville.pruferAngle q μ w w' 0 α₀ 0
      rw [SturmLiouville.pruferAngle_self]
      exact (pruferInitAngle_mem α).1
    simpa only [Int.cast_zero, zero_mul] using
      SturmLiouville.angle_gt_int_mul_pi hθ_cont hθ_deriv
        (left_mem_Ico.mpr Real.pi_pos) 0 ha0 Real.pi (right_mem_Ioc.mpr Real.pi_pos)
  have hk_nn : 0 ≤ k := by
    by_contra! hlt
    have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have hβ₀_le : β₀ ≤ Real.pi := (pruferEndRem_mem α).2
    linarith [show θ Real.pi ≤ 0 by nlinarith [Real.pi_pos]]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk_nn).symm⟩
  have hθPi : θ Real.pi = (m : ℝ) * Real.pi + β₀ := by
    push_cast at hk
    linarith
  have hw_roots : SturmLiouville.HasExactRoots w 0 Real.pi m := by
    refine SturmLiouville.hasExactRoots_of_pruferAngle_bounds Real.pi_pos hw_sol hw_ne hw'_0 hw_0
      ?_ ?_
    · rw [SturmLiouville.pruferAngle_self]
      exact pruferInitAngle_mem α
    · change θ Real.pi ∈ Set.Ioc ((m : ℝ) * Real.pi) (((m : ℝ) + 1) * Real.pi)
      rw [hθPi]
      exact ⟨by linarith [(pruferEndRem_mem α).1], by linarith [(pruferEndRem_mem α).2]⟩
  have hv_roots : SturmLiouville.HasExactRoots v 0 Real.pi m := by
    have hvw : (fun t ↦ s * w t) = v := by
      ext t
      dsimp only [w]
      linear_combination v t * hs_sq
    simpa only [hvw] using hw_roots.const_mul hs_ne
  exact ⟨w, w', m, hw_sol, hw_ne, hw'_0, hw_0, hθPi, hv_roots⟩

private lemma slEigvec_ne_zero (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    slEigvec α q₀ k ≠ 0 := by
  intro h0
  have hn := norm_energyValL_slEigvec α q₀ k
  rw [h0, map_zero, norm_zero] at hn
  exact zero_ne_one hn

private lemma exists_prufer_slEigvec (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (n : ℕ) :
    ∃ w w' : ℝ → ℝ,
      SturmLiouville.IsSlOdeSolOn q₀ (slEigval α q₀ (n + 1)) w w' 0 Real.pi ∧
      (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, w t ^ 2 + w' t ^ 2 ≠ 0) ∧
      w' 0 = SturmLiouville.pruferRadius w w' 0 * Real.cos (pruferInitAngle α) ∧
      w 0 = SturmLiouville.pruferRadius w w' 0 * Real.sin (pruferInitAngle α) ∧
      SturmLiouville.pruferAngle q₀ (slEigval α q₀ (n + 1)) w w' 0 (pruferInitAngle α)
        Real.pi = (n : ℝ) * Real.pi + pruferEndRem α := by
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ :=
    exists_mem_Ioo_energyFun_ne_zero (slEigvec_ne_zero α q₀ (n + 1))
  let φ' : ℝ → ℝ := fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos
    (slEigvecWkp α q₀ (n + 1)) (Set.projIcc 0 Real.pi Real.pi_pos.le t)
  have hbc0 : energyFun (slEigvec α q₀ (n + 1)) 0 * Real.cos α + φ' 0 * Real.sin α = 0 := by
    dsimp only [φ']
    rw [Set.projIcc_of_mem Real.pi_pos.le (left_mem_Icc.mpr Real.pi_pos.le)]
    exact left_bc_slEigvec α q₀ (n + 1)
  have hbcPi :
      energyFun (slEigvec α q₀ (n + 1)) Real.pi * Real.cos α + φ' Real.pi * Real.sin α = 0 := by
    dsimp only [φ']
    rw [Set.projIcc_of_mem Real.pi_pos.le (right_mem_Icc.mpr Real.pi_pos.le)]
    exact right_bc_slEigvec α q₀ (n + 1)
  obtain ⟨w, w', m, hsol, hne, hw'_0, hw_0, hθPi, hm_roots⟩ :=
    exists_sign_pruferAngle_of_bc α (isSlOdeSolOn_slEigvec α q₀ (n + 1))
      ⟨x₁, Set.Ioo_subset_Icc_self hx₁_mem, hx₁_ne⟩ hbc0 hbcPi
  have hphi_exact :
      SturmLiouville.HasExactRoots (energyFun (slEigvec α q₀ (n + 1))) 0 Real.pi n :=
    hasExactRoots_slEigvec α q₀ (n + 1)
  obtain rfl : m = n := SturmLiouville.hasExactRoots_unique hm_roots hphi_exact
  exact ⟨w, w', hsol, hne, hw'_0, hw_0, hθPi⟩

private lemma exists_prufer_weakNonlinearSol {α : ℝ}
    {q₀ : SturmLiouville.IntervalL2 0 Real.pi} {lam δ : ℝ}
    {u : SturmLiouville.EnergySpace Real.pi_pos α α}
    (hu_ne : u ≠ 0) (hu_sol : IsWeakNonlinearSol α q₀ lam δ u) :
    ∃ w w' : ℝ → ℝ, ∃ m : ℕ,
      SturmLiouville.IsSlOdeSolOn (nonlinearShiftPotential α q₀ δ u) lam w w' 0 Real.pi ∧
      (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, w t ^ 2 + w' t ^ 2 ≠ 0) ∧
      w' 0 = SturmLiouville.pruferRadius w w' 0 * Real.cos (pruferInitAngle α) ∧
      w 0 = SturmLiouville.pruferRadius w w' 0 * Real.sin (pruferInitAngle α) ∧
      SturmLiouville.pruferAngle (nonlinearShiftPotential α q₀ δ u) lam w w' 0
        (pruferInitAngle α) Real.pi = (m : ℝ) * Real.pi + pruferEndRem α ∧
      SturmLiouville.HasExactRoots (energyFun u) 0 Real.pi m := by
  obtain ⟨wu, -, -, hwu_lbc, hwu_rbc, hwu_ode⟩ := exists_wkp_two_of_isWeakNonlinearSol hu_sol
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := exists_mem_Ioo_energyFun_ne_zero hu_ne
  let u' : ℝ → ℝ := fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos wu
    (Set.projIcc 0 Real.pi Real.pi_pos.le t)
  have hbc0 : energyFun u 0 * Real.cos α + u' 0 * Real.sin α = 0 := by
    dsimp only [u']
    rw [Set.projIcc_of_mem Real.pi_pos.le (left_mem_Icc.mpr Real.pi_pos.le)]
    exact hwu_lbc
  have hbcPi : energyFun u Real.pi * Real.cos α + u' Real.pi * Real.sin α = 0 := by
    dsimp only [u']
    rw [Set.projIcc_of_mem Real.pi_pos.le (right_mem_Icc.mpr Real.pi_pos.le)]
    exact hwu_rbc
  exact exists_sign_pruferAngle_of_bc α hwu_ode
    ⟨x₀, Set.Ioo_subset_Icc_self hx₀_mem, hx₀_ne⟩ hbc0 hbcPi

private lemma exists_Ioo_energyFun_sq_pos {α : ℝ}
    {u : SturmLiouville.EnergySpace Real.pi_pos α α} (hu : u ≠ 0) :
    ∃ c d : ℝ, c < d ∧ Set.Ioo c d ⊆ Set.Ioo 0 Real.pi ∧
      ∀ x ∈ Set.Ioo c d, 0 < energyFun u x ^ 2 := by
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := exists_mem_Ioo_energyFun_ne_zero hu
  have hne_nhds : ∀ᶠ x in 𝓝 x₀, energyFun u x ≠ 0 :=
    (continuous_energyFun u).continuousAt.eventually_ne hx₀_ne
  have hmem : {x | x ∈ Set.Ioo (0 : ℝ) Real.pi ∧ energyFun u x ≠ 0} ∈ 𝓝 x₀ :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds hx₀_mem) hne_nhds
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨x₀ - r, x₀ + r, by linarith, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hr (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))).1
  · exact sq_pos_iff.mpr (hr (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))).2

/-- Nodal nonexistence for the focusing nonlinear boundary value problem `(NP_1)`: when
`λ ≥ λ_k(q₀)`, there is no nonzero weak solution with at most `k - 1` roots in `(0, π)`. -/
theorem lem1_i (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi) {k : ℕ} (hk : 1 ≤ k)
    {lam : ℝ} (hlam : slEigval α q₀ k ≤ lam) :
    ¬ ∃ u : SturmLiouville.EnergySpace Real.pi_pos α α,
      u ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam 1 u ∧
      SturmLiouville.HasAtMostRoots (energyFun u) 0 Real.pi (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rintro ⟨u, hu_ne, hu_sol, hu_roots⟩
  obtain ⟨w₁, w₁', hsol₁, hne₁, hw₁'_0, hw₁_0, hθ₁Pi⟩ := exists_prufer_slEigvec α q₀ n
  obtain ⟨w₂, w₂', m, hsol₂, hne₂, hw₂'_0, hw₂_0, hθ₂Pi, hm_roots⟩ :=
    exists_prufer_weakNonlinearSol hu_ne hu_sol
  obtain ⟨c, d, hcd, hsub, hpos⟩ := exists_Ioo_energyFun_sq_pos hu_ne
  have hle : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi),
      slEigval α q₀ (n + 1) - q₀ s ≤ lam - nonlinearShiftPotential α q₀ 1 u s := by
    filter_upwards [nonlinearShiftPotential_ae α q₀ 1 u] with s hs
    have hsq := sq_nonneg (energyFun u s)
    rw [hs]
    linarith
  have hlt : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo c d),
      slEigval α q₀ (n + 1) - q₀ s < lam - nonlinearShiftPotential α q₀ 1 u s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (nonlinearShiftPotential_ae α q₀ 1 u), ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
    have hs_pos := hpos s hs_mem
    rw [hs]
    linarith
  have hθ_lt := SturmLiouville.pruferAngle_lt_of_open Real.pi_pos hsol₁ hsol₂ hne₁ hne₂
    hw₁'_0 hw₁_0 hw₂'_0 hw₂_0 (by simp) hle hcd hsub hlt
  rw [hθ₁Pi, hθ₂Pi] at hθ_lt
  have hnm : n < m := by
    exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (n : ℝ) * Real.pi < (m : ℝ) * Real.pi)
      Real.pi_pos.le
  exact SturmLiouville.not_hasAtMostRoots_of_hasExactRoots_gt hm_roots hnm hu_roots

/-- Nodal nonexistence for the defocusing nonlinear boundary value problem `(NP_{-1})`: when
`λ ≤ λ_k(q₀)`, there is no nonzero weak solution with at least `k - 1` roots in `(0, π)`. -/
theorem lem1_ii (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi) {k : ℕ} (hk : 1 ≤ k)
    {lam : ℝ} (hlam : lam ≤ slEigval α q₀ k) :
    ¬ ∃ u : SturmLiouville.EnergySpace Real.pi_pos α α,
      u ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam (-1) u ∧
      SturmLiouville.HasAtLeastRoots (energyFun u) 0 Real.pi (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rintro ⟨u, hu_ne, hu_sol, hu_roots⟩
  obtain ⟨w₁, w₁', m, hsol₁, hne₁, hw₁'_0, hw₁_0, hθ₁Pi, hm_roots⟩ :=
    exists_prufer_weakNonlinearSol hu_ne hu_sol
  obtain ⟨w₂, w₂', hsol₂, hne₂, hw₂'_0, hw₂_0, hθ₂Pi⟩ := exists_prufer_slEigvec α q₀ n
  obtain ⟨c, d, hcd, hsub, hpos⟩ := exists_Ioo_energyFun_sq_pos hu_ne
  have hle : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi),
      lam - nonlinearShiftPotential α q₀ (-1) u s ≤ slEigval α q₀ (n + 1) - q₀ s := by
    filter_upwards [nonlinearShiftPotential_ae α q₀ (-1) u] with s hs
    have hsq := sq_nonneg (energyFun u s)
    rw [hs]
    linarith
  have hlt : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo c d),
      lam - nonlinearShiftPotential α q₀ (-1) u s < slEigval α q₀ (n + 1) - q₀ s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (nonlinearShiftPotential_ae α q₀ (-1) u),
      ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
    have hs_pos := hpos s hs_mem
    rw [hs]
    linarith
  have hθ_lt := SturmLiouville.pruferAngle_lt_of_open Real.pi_pos hsol₁ hsol₂ hne₁ hne₂
    hw₁'_0 hw₁_0 hw₂'_0 hw₂_0 (by simp) hle hcd hsub hlt
  rw [hθ₁Pi, hθ₂Pi] at hθ_lt
  have hmn : m < n := by
    exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (m : ℝ) * Real.pi < (n : ℝ) * Real.pi)
      Real.pi_pos.le
  exact SturmLiouville.not_hasAtLeastRoots_of_hasExactRoots_lt hm_roots hmn hu_roots

/-- Combined nodal nonexistence theorem for `(NP_1)` and `(NP_{-1})` on `(0, π)`. -/
theorem lem1 (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    (∀ {lam : ℝ}, slEigval α q₀ k ≤ lam →
      ¬ ∃ u : SturmLiouville.EnergySpace Real.pi_pos α α,
        u ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam 1 u ∧
        SturmLiouville.HasAtMostRoots (energyFun u) 0 Real.pi (k - 1)) ∧
    (∀ {lam : ℝ}, lam ≤ slEigval α q₀ k →
      ¬ ∃ u : SturmLiouville.EnergySpace Real.pi_pos α α,
        u ≠ 0 ∧ IsWeakNonlinearSol α q₀ lam (-1) u ∧
        SturmLiouville.HasAtLeastRoots (energyFun u) 0 Real.pi (k - 1)) :=
  ⟨fun hlam ↦ lem1_i α q₀ hk hlam, fun hlam ↦ lem1_ii α q₀ hk hlam⟩

end Papers.arxiv_1809_00229

end
