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

public import PaperLib.Analysis.SturmLiouville.Perturbation

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Definitions and Shared API for Inverse Spectral Optimization and Nonlinear Sturm Nodes

Core definitions and API lemmas on `(0, π)` with separated boundary parameter `α : ℝ` for the
formalization of Y. Sh. Ilyasov and N. F. Valeev,
*On an inverse spectral problem and a generalized Sturm's nodal theorem for nonlinear boundary value
problems* (`arXiv:1809.00229`).

## Main declarations

* `Papers.arxiv_1809_00229.energyFun`: canonical continuous extension of
  `u : SturmLiouville.EnergySpace Real.pi_pos α α` to `ℝ → ℝ` via `Set.projIcc`.
* `Papers.arxiv_1809_00229.slEigval`, `Papers.arxiv_1809_00229.slEigvec`,
  `Papers.arxiv_1809_00229.slEigvecWkp`: 1-indexed (`k ≥ 1`) Sturm–Liouville eigenvalues,
  variational eigenfunctions, and `W^{2,2}(0, π)` eigenfunction lifts on `(0, π)`.
* `Papers.arxiv_1809_00229.spectralLevelSet`, `Papers.arxiv_1809_00229.IsInverseSpectralMin`:
  the admissible set `{q ∈ L²(0, π) | λ_k(q) = λ}` and the 1-parameter inverse spectral
  optimization problem `P(k)`.
* `Papers.arxiv_1809_00229.energyFunPowLp`,
  `Papers.arxiv_1809_00229.nonlinearShiftPotential`,
  `Papers.arxiv_1809_00229.IsWeakNonlinearSol`: shifted potential `q₀ - δ u²`, weak solutions of
  `-u'' + q₀ u = λ u + δ u³` under separated boundary conditions, and their equivalence with the
  shifted linear eigenvalue problem plus `W^{2,2}(0, π)` elliptic regularity.

## Source correspondence

* `main.tex` (, , `P(k)` at L163-168).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_1809_00229

section EnergyFunSection

variable {α : ℝ}

/-- Canonical continuous extension of `u : SturmLiouville.EnergySpace Real.pi_pos α α` to
`ℝ → ℝ` via projection onto `[0, π]`. -/
def energyFun (u : SturmLiouville.EnergySpace Real.pi_pos α α) (x : ℝ) : ℝ :=
  SturmLiouville.energyRepL Real.pi_pos α α u (Set.projIcc 0 Real.pi Real.pi_pos.le x)

/-- Definitional unfolding of `energyFun`. -/
theorem energyFun_def (α : ℝ) :
    (energyFun (α := α)) = fun u x ↦
      SturmLiouville.energyRepL Real.pi_pos α α u (Set.projIcc 0 Real.pi Real.pi_pos.le x) :=
  (rfl)

@[simp]
theorem energyFun_apply (u : SturmLiouville.EnergySpace Real.pi_pos α α) (x : ℝ) :
    energyFun u x =
      SturmLiouville.energyRepL Real.pi_pos α α u (Set.projIcc 0 Real.pi Real.pi_pos.le x) :=
  (rfl)

/-- Continuity of `energyFun u` on `ℝ`. -/
theorem continuous_energyFun (u : SturmLiouville.EnergySpace Real.pi_pos α α) :
    Continuous (energyFun u) :=
  (SturmLiouville.energyRepL Real.pi_pos α α u).continuous.comp continuous_projIcc

/-- Zero property of `energyFun`. -/
theorem energyFun_zero (x : ℝ) : energyFun (0 : SturmLiouville.EnergySpace Real.pi_pos α α) x = 0 :=
  by simp [energyFun_apply]

/-- Additivity of `energyFun`. -/
theorem energyFun_add (u v : SturmLiouville.EnergySpace Real.pi_pos α α) (x : ℝ) :
    energyFun (u + v) x = energyFun u x + energyFun v x := by
  simp [energyFun_apply]

/-- Scalar homogeneity of `energyFun`. -/
theorem energyFun_smul (c : ℝ) (u : SturmLiouville.EnergySpace Real.pi_pos α α) (x : ℝ) :
    energyFun (c • u) x = c * energyFun u x := by
  simp [energyFun_apply, smul_eq_mul]

/-- Negation property of `energyFun`. -/
theorem energyFun_neg (u : SturmLiouville.EnergySpace Real.pi_pos α α) (x : ℝ) :
    energyFun (-u) x = -energyFun u x := by
  simp [energyFun_apply]

/-- Subtraction property of `energyFun`. -/
theorem energyFun_sub (u v : SturmLiouville.EnergySpace Real.pi_pos α α) (x : ℝ) :
    energyFun (u - v) x = energyFun u x - energyFun v x := by
  simp [energyFun_apply]

/-- Value of `energyFun u` at a point of `[0, π]`. -/
theorem energyFun_of_mem_Icc (u : SturmLiouville.EnergySpace Real.pi_pos α α)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) :
    energyFun u x = SturmLiouville.energyRepL Real.pi_pos α α u ⟨x, hx⟩ := by
  rw [energyFun_apply, Set.projIcc_of_mem Real.pi_pos.le hx]

/-- Almost-everywhere agreement of `energyValL Real.pi_pos α α u` and `energyFun u` on `(0, π)`. -/
theorem energyValL_ae_eq_energyFun (u : SturmLiouville.EnergySpace Real.pi_pos α α) :
    (SturmLiouville.energyValL Real.pi_pos α α u : ℝ → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] energyFun u := by
  rw [SturmLiouville.energyValL_apply]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.pi_pos
    (u : SturmLiouville.IntervalH1 0 Real.pi)

/-- Injectivity of `energyValL Real.pi_pos α α`. -/
theorem energyValL_injective :
    Function.Injective (SturmLiouville.energyValL Real.pi_pos α α) := fun _ _ h ↦ by
  simp only [SturmLiouville.energyValL_apply] at h
  exact Subtype.ext (TauCeti.W1p.ext_value h)

/-- An energy-space element whose continuous representative vanishes on `(0, π)` is zero. -/
theorem eq_zero_of_eqOn_Ioo_energyFun {u : SturmLiouville.EnergySpace Real.pi_pos α α}
    (h : Set.EqOn (energyFun u) 0 (Set.Ioo (0 : ℝ) Real.pi)) : u = 0 := by
  apply energyValL_injective
  rw [map_zero]
  apply MeasureTheory.Lp.ext
  filter_upwards [energyValL_ae_eq_energyFun u,
    MeasureTheory.Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
    ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxI
  rw [hx1, hx2, Pi.zero_apply]
  exact h hxI

/-- Injectivity of `energyFun` on `EnergySpace Real.pi_pos α α`. -/
theorem energyFun_injective :
    Function.Injective (energyFun (α := α)) := fun u v huv ↦ by
  have hsub : energyFun (u - v) = 0 := by
    ext x
    rw [sub_eq_add_neg, energyFun_add, show (-v : SturmLiouville.EnergySpace Real.pi_pos α α) =
      (-1 : ℝ) • v from (neg_one_smul ℝ v).symm, energyFun_smul, Pi.zero_apply]
    have hpt := congrFun huv x
    linarith
  exact sub_eq_zero.mp (eq_zero_of_eqOn_Ioo_energyFun fun x _ ↦ congrFun hsub x)

/-- If `u ≠ 0` in `EnergySpace Real.pi_pos α α`, then `energyFun u x₀ ≠ 0` for some
`x₀ ∈ (0, π)`. -/
theorem exists_mem_Ioo_energyFun_ne_zero {u : SturmLiouville.EnergySpace Real.pi_pos α α}
    (hu : u ≠ 0) : ∃ x₀ ∈ Set.Ioo (0 : ℝ) Real.pi, energyFun u x₀ ≠ 0 := by
  by_contra! hzero
  exact hu (eq_zero_of_eqOn_Ioo_energyFun hzero)

/-- `MemLp` of `(energyFun u) ^ m` in `L²(0, π)` for every `m : ℕ`. -/
theorem energyFun_pow_memLp (u : SturmLiouville.EnergySpace Real.pi_pos α α) (m : ℕ) :
    MemLp (fun x ↦ energyFun u x ^ m) 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  have hcont : Continuous (fun x ↦ energyFun u x ^ m) := (continuous_energyFun u).pow m
  exact MemLp.of_bound hcont.aestronglyMeasurable
    (‖SturmLiouville.energyRepL Real.pi_pos α α u‖ ^ m) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        simpa only [energyFun_apply, Real.norm_eq_abs] using
          (SturmLiouville.energyRepL Real.pi_pos α α u).norm_coe_le_norm
            (Set.projIcc 0 Real.pi Real.pi_pos.le x)) m)

/-- The canonical `L²(0, π)` element representing `(energyFun u) ^ m`. -/
def energyFunPowLp (u : SturmLiouville.EnergySpace Real.pi_pos α α) (m : ℕ) :
    SturmLiouville.IntervalL2 0 Real.pi :=
  (energyFun_pow_memLp u m).toLp (fun x ↦ energyFun u x ^ m)

/-- Almost-everywhere evaluation of `energyFunPowLp`. -/
theorem energyFunPowLp_ae (u : SturmLiouville.EnergySpace Real.pi_pos α α) (m : ℕ) :
    (energyFunPowLp u m : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      fun x ↦ energyFun u x ^ m :=
  (energyFun_pow_memLp u m).coeFn_toLp

/-- Pointwise inner product with `energyFunPowLp u 3`. -/
theorem inner_energyFunPowLp_three_energyValL
    (u v : SturmLiouville.EnergySpace Real.pi_pos α α) :
    ⟪energyFunPowLp u 3, SturmLiouville.energyValL Real.pi_pos α α v⟫_ℝ =
      ∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun u x ^ 3 * energyFun v x := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [energyFunPowLp_ae u 3, energyValL_ae_eq_energyFun v] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

end EnergyFunSection

section SpectralIndexing

/-- 1-indexed (`k ≥ 1`) Sturm–Liouville eigenvalue `λ_k(q)` on `(0, π)` with separated boundary
parameter `α` at both endpoints (`k = 0` maps to the principal eigenvalue `λ_1(q)` via `k - 1`). -/
def slEigval (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) : ℝ :=
  SturmLiouville.eigval Real.pi_pos α α q (k - 1)

/-- Definitional unfolding of `slEigval`. -/
theorem slEigval_def (α : ℝ) :
    slEigval α = fun q k ↦ SturmLiouville.eigval Real.pi_pos α α q (k - 1) :=
  (rfl)

@[simp]
theorem slEigval_apply (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    slEigval α q k = SturmLiouville.eigval Real.pi_pos α α q (k - 1) :=
  (rfl)

/-- 1-indexed (`k ≥ 1`) normalized variational Sturm–Liouville eigenfunction `φ_k(q)` in
`EnergySpace Real.pi_pos α α`. -/
def slEigvec (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    SturmLiouville.EnergySpace Real.pi_pos α α :=
  SturmLiouville.eigvec Real.pi_pos α α q (k - 1)

/-- Definitional unfolding of `slEigvec`. -/
theorem slEigvec_def (α : ℝ) :
    slEigvec α = fun q k ↦ SturmLiouville.eigvec Real.pi_pos α α q (k - 1) :=
  (rfl)

@[simp]
theorem slEigvec_apply (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    slEigvec α q k = SturmLiouville.eigvec Real.pi_pos α α q (k - 1) :=
  (rfl)

/-- 1-indexed (`k ≥ 1`) `W^{2,2}(0, π)` lift of `slEigvec α q k`. -/
def slEigvecWkp (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    TauCeti.Wkp MeasureTheory.volume (SturmLiouville.IntervalDomain 0 Real.pi) 2 2 :=
  SturmLiouville.eigvecWkp Real.pi_pos α α q (k - 1)

/-- Definitional unfolding of `slEigvecWkp`. -/
theorem slEigvecWkp_def (α : ℝ) :
    slEigvecWkp α = fun q k ↦ SturmLiouville.eigvecWkp Real.pi_pos α α q (k - 1) :=
  (rfl)

@[simp]
theorem slEigvecWkp_apply (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    slEigvecWkp α q k = SturmLiouville.eigvecWkp Real.pi_pos α α q (k - 1) :=
  (rfl)

/-- Strict monotonicity of 1-indexed eigenvalues for `1 ≤ j < k`. -/
theorem slEigval_strictMono (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    slEigval α q j < slEigval α q k := by
  rw [slEigval_apply, slEigval_apply]
  exact SturmLiouville.strictMono_eigval Real.pi_pos α α q (by omega)

/-- Monotonicity of 1-indexed eigenvalues for `1 ≤ j ≤ k`. -/
theorem slEigval_monotone (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    slEigval α q j ≤ slEigval α q k := by
  rw [slEigval_apply, slEigval_apply]
  exact SturmLiouville.monotone_eigval Real.pi_pos α α q (by omega)

/-- Unit `L²(0, π)` normalization of `slEigvec α q k`. -/
theorem norm_energyValL_slEigvec (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    ‖SturmLiouville.energyValL Real.pi_pos α α (slEigvec α q k)‖ = 1 := by
  rw [slEigvec_apply]
  exact SturmLiouville.norm_energyValL_eigvec Real.pi_pos α α q (k - 1)

/-- Exact interior root count `k - 1` on `(0, π)` for `slEigvec α q k`. -/
theorem hasExactRoots_slEigvec (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    SturmLiouville.HasExactRoots (energyFun (slEigvec α q k)) 0 Real.pi (k - 1) := by
  simpa only [energyFun_def, slEigvec_apply] using
    SturmLiouville.sturm_oscillation Real.pi_pos α α q (k - 1)

/-- `lowerOrder 1` restriction of `slEigvecWkp α q k` equals `(slEigvec α q k : IntervalH1)`. -/
theorem lowerOrder_slEigvecWkp (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    TauCeti.Wkp.lowerOrder 1 (slEigvecWkp α q k) =
      (slEigvec α q k : SturmLiouville.IntervalH1 0 Real.pi) := by
  rw [slEigvecWkp_apply, slEigvec_apply]
  exact SturmLiouville.lowerOrder_eigvecWkp Real.pi_pos α α q (k - 1)

/-- `Wkp.value 2` of `slEigvecWkp α q k` equals `energyValL` of `slEigvec α q k`. -/
theorem value_slEigvecWkp (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    TauCeti.Wkp.value 2 (slEigvecWkp α q k) =
      SturmLiouville.energyValL Real.pi_pos α α (slEigvec α q k) := by
  rw [slEigvecWkp_apply, slEigvec_apply]
  exact SturmLiouville.value_eigvecWkp Real.pi_pos α α q (k - 1)

/-- Carathéodory ODE property for `slEigvec α q k` and `slEigvecWkp α q k` on `[0, π]`. -/
theorem isSlOdeSolOn_slEigvec (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    SturmLiouville.IsSlOdeSolOn q (slEigval α q k) (energyFun (slEigvec α q k))
      (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (slEigvecWkp α q k)
        (Set.projIcc 0 Real.pi Real.pi_pos.le t)) 0 Real.pi := by
  have h := SturmLiouville.isSlOdeSolOn_eigvecWkp Real.pi_pos α α q (k - 1)
  have hfun : (fun t ↦ SturmLiouville.energyRepL Real.pi_pos α α
      (SturmLiouville.eigvec Real.pi_pos α α q (k - 1))
      (Set.projIcc 0 Real.pi Real.pi_pos.le t)) = energyFun (slEigvec α q k) := by
    ext t
    rw [energyFun_apply, slEigvec_apply]
  rwa [hfun, ← slEigval_apply α q k, ← slEigvecWkp_apply α q k] at h

/-- Left separated boundary condition at `0` for `slEigvec α q k`. -/
theorem left_bc_slEigvec (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    energyFun (slEigvec α q k) 0 * Real.cos α +
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (slEigvecWkp α q k)
        ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ * Real.sin α = 0 := by
  rw [energyFun_of_mem_Icc _ (left_mem_Icc.2 Real.pi_pos.le), slEigvec_apply, slEigvecWkp_apply]
  exact SturmLiouville.left_bc_eigvecWkp Real.pi_pos α α q (k - 1)

/-- Right separated boundary condition at `π` for `slEigvec α q k`. -/
theorem right_bc_slEigvec (α : ℝ) (q : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    energyFun (slEigvec α q k) Real.pi * Real.cos α +
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (slEigvecWkp α q k)
        ⟨Real.pi, right_mem_Icc.2 Real.pi_pos.le⟩ * Real.sin α = 0 := by
  rw [energyFun_of_mem_Icc _ (right_mem_Icc.2 Real.pi_pos.le), slEigvec_apply, slEigvecWkp_apply]
  exact SturmLiouville.right_bc_eigvecWkp Real.pi_pos α α q (k - 1)

end SpectralIndexing

section InverseOptimizationAndNonlinearBVP

/-- Admissible set `{q ∈ L²(0, π) | λ_k(q) = λ}` for problem `P(k)`. -/
def spectralLevelSet (α : ℝ) (k : ℕ) (lam : ℝ) : Set (SturmLiouville.IntervalL2 0 Real.pi) :=
  {q | slEigval α q k = lam}

/-- Definitional unfolding of `spectralLevelSet`. -/
theorem spectralLevelSet_def (α : ℝ) (k : ℕ) (lam : ℝ) :
    spectralLevelSet α k lam = {q | slEigval α q k = lam} :=
  (rfl)

@[simp]
theorem mem_spectralLevelSet_iff (α : ℝ) (k : ℕ) (lam : ℝ)
    (q : SturmLiouville.IntervalL2 0 Real.pi) :
    q ∈ spectralLevelSet α k lam ↔ slEigval α q k = lam := Iff.rfl

/-- Nonemptiness of `spectralLevelSet α k lam` for every `α`, `k`, and `lam : ℝ` via constant
potential shifts. -/
theorem nonempty_spectralLevelSet (α : ℝ) (k : ℕ) (lam : ℝ) :
    (spectralLevelSet α k lam).Nonempty := by
  let c : ℝ := lam - slEigval α 0 k
  refine ⟨0 + MeasureTheory.Lp.const 2
    (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) c, ?_⟩
  rw [mem_spectralLevelSet_iff, slEigval_apply,
    SturmLiouville.eigval_add_const Real.pi_pos α α 0 c (k - 1)]
  dsimp only [c]
  rw [slEigval_apply]
  ring

/-- `qHat` is a solution to the inverse spectral optimization problem `P(k)` for target
potential `q₀`, eigenvalue index `k`, and target eigenvalue `lam`. -/
def IsInverseSpectralMin (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (k : ℕ) (lam : ℝ) (qHat : SturmLiouville.IntervalL2 0 Real.pi) : Prop :=
  qHat ∈ spectralLevelSet α k lam ∧
    IsMinOn (fun q ↦ ‖q₀ - q‖) (spectralLevelSet α k lam) qHat

/-- Definitional unfolding of `IsInverseSpectralMin`. -/
theorem isInverseSpectralMin_def (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (k : ℕ) (lam : ℝ) (qHat : SturmLiouville.IntervalL2 0 Real.pi) :
    IsInverseSpectralMin α q₀ k lam qHat =
      (qHat ∈ spectralLevelSet α k lam ∧
        IsMinOn (fun q ↦ ‖q₀ - q‖) (spectralLevelSet α k lam) qHat) :=
  (rfl)

@[simp]
theorem isInverseSpectralMin_iff (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (k : ℕ) (lam : ℝ) (qHat : SturmLiouville.IntervalL2 0 Real.pi) :
    IsInverseSpectralMin α q₀ k lam qHat ↔
      slEigval α qHat k = lam ∧
        ∀ q : SturmLiouville.IntervalL2 0 Real.pi,
          slEigval α q k = lam → ‖q₀ - qHat‖ ≤ ‖q₀ - q‖ := by
  simp only [IsInverseSpectralMin, mem_spectralLevelSet_iff, isMinOn_iff]

/-- Characterization of `IsInverseSpectralMin` in terms of `sInf`. -/
theorem isInverseSpectralMin_iff_sInf (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (k : ℕ) (lam : ℝ) (qHat : SturmLiouville.IntervalL2 0 Real.pi) :
    IsInverseSpectralMin α q₀ k lam qHat ↔
      slEigval α qHat k = lam ∧
        ‖q₀ - qHat‖ = sInf ((fun q ↦ ‖q₀ - q‖) '' spectralLevelSet α k lam) := by
  rw [isInverseSpectralMin_iff]
  constructor
  · rintro ⟨hlam, hmin⟩
    refine ⟨hlam, le_antisymm ?_ ?_⟩
    · refine le_csInf ((nonempty_spectralLevelSet α k lam).image _) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hmin q hq
    · exact csInf_le ⟨0, by rintro _ ⟨q, _, rfl⟩; exact norm_nonneg _⟩ ⟨qHat, hlam, rfl⟩
  · rintro ⟨hlam, hsInf⟩
    refine ⟨hlam, fun q hq ↦ ?_⟩
    rw [hsInf]
    exact csInf_le ⟨0, by rintro _ ⟨p, _, rfl⟩; exact norm_nonneg _⟩ ⟨q, hq, rfl⟩

/-- Equivalence of minimizing `‖q₀ - q‖` and minimizing `‖q₀ - q‖ ^ 2` on `spectralLevelSet`. -/
theorem isInverseSpectralMin_iff_sq (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (k : ℕ) (lam : ℝ) (qHat : SturmLiouville.IntervalL2 0 Real.pi) :
    IsInverseSpectralMin α q₀ k lam qHat ↔
      qHat ∈ spectralLevelSet α k lam ∧
        IsMinOn (fun q ↦ ‖q₀ - q‖ ^ 2) (spectralLevelSet α k lam) qHat := by
  rw [isInverseSpectralMin_iff, mem_spectralLevelSet_iff, isMinOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · exact pow_le_pow_left₀ (norm_nonneg _) (h q hq) 2
  · exact le_of_sq_le_sq (h q hq) (norm_nonneg _)

/-- The shifted potential `q₀ - δ u²` in `L²(0, π)`. -/
def nonlinearShiftPotential (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi) (δ : ℝ)
    (u : SturmLiouville.EnergySpace Real.pi_pos α α) :
    SturmLiouville.IntervalL2 0 Real.pi :=
  q₀ - δ • energyFunPowLp u 2

/-- Definitional unfolding of `nonlinearShiftPotential`. -/
theorem nonlinearShiftPotential_def (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (δ : ℝ) (u : SturmLiouville.EnergySpace Real.pi_pos α α) :
    nonlinearShiftPotential α q₀ δ u = q₀ - δ • energyFunPowLp u 2 :=
  (rfl)

/-- Scaling of `energyFunPowLp (c • u) 2` as `c ^ 2 • energyFunPowLp u 2`. -/
theorem energyFunPowLp_smul_two {α : ℝ} (c : ℝ)
    (u : SturmLiouville.EnergySpace Real.pi_pos α α) :
    energyFunPowLp (c • u) 2 = (c ^ 2) • energyFunPowLp u 2 := by
  apply MeasureTheory.Lp.ext
  filter_upwards [energyFunPowLp_ae (c • u) 2,
    MeasureTheory.Lp.coeFn_smul (c ^ 2) (energyFunPowLp u 2),
    energyFunPowLp_ae u 2] with x hx1 hsmul hx2
  rw [hx1, hsmul, Pi.smul_apply, smul_eq_mul, hx2, energyFun_smul]
  ring

/-- `L²(0, π)` inner product of `energyFunPowLp u 2` with `h : IntervalL2 0 Real.pi`. -/
theorem inner_energyFunPowLp_two {α : ℝ}
    (u : SturmLiouville.EnergySpace Real.pi_pos α α)
    (h : SturmLiouville.IntervalL2 0 Real.pi) :
    ⟪energyFunPowLp u 2, h⟫_ℝ =
      ∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun u x ^ 2 * h x := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [energyFunPowLp_ae u 2] with x hx
  rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

/-- `eigvalDeriv` on `1`-indexed `slEigvec α q k` written via `energyFun`. -/
theorem eigvalDeriv_apply_slEigvec {α : ℝ}
    (q h : SturmLiouville.IntervalL2 0 Real.pi) (k : ℕ) :
    SturmLiouville.eigvalDeriv Real.pi_pos α α q (k - 1) h =
      ∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun (slEigvec α q k) x ^ 2 * h x := by
  simpa only [energyFun_apply, slEigvec_apply] using
    SturmLiouville.eigvalDeriv_apply Real.pi_pos α α q (k - 1) h

/-- Almost-everywhere formula `q₀(x) - δ u(x)²` for `nonlinearShiftPotential α q₀ δ u`. -/
theorem nonlinearShiftPotential_ae (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (δ : ℝ) (u : SturmLiouville.EnergySpace Real.pi_pos α α) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
      nonlinearShiftPotential α q₀ δ u x = q₀ x - δ * energyFun u x ^ 2 := by
  rw [nonlinearShiftPotential_def]
  filter_upwards [MeasureTheory.Lp.coeFn_sub q₀ (δ • energyFunPowLp u 2),
    MeasureTheory.Lp.coeFn_smul δ (energyFunPowLp u 2),
    energyFunPowLp_ae u 2] with x hsub hsmul hpow
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hpow]

/-- Weak solution predicate for the nonlinear boundary value problem `(NP_δ)`:
`-u'' + q₀(x) u = λ u + δ u³` on `(0, π)` subject to separated boundary conditions
`u(0) cos α + u'(0) sin α = 0` and `u(π) cos α + u'(π) sin α = 0`. -/
def IsWeakNonlinearSol (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (lam δ : ℝ) (u : SturmLiouville.EnergySpace Real.pi_pos α α) : Prop :=
  ∀ v : SturmLiouville.EnergySpace Real.pi_pos α α,
    SturmLiouville.slBilinForm Real.pi_pos α α q₀ u v =
      lam * ⟪SturmLiouville.energyValL Real.pi_pos α α u,
        SturmLiouville.energyValL Real.pi_pos α α v⟫_ℝ +
      δ * ∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun u x ^ 3 * energyFun v x

/-- Definitional unfolding of `IsWeakNonlinearSol`. -/
theorem isWeakNonlinearSol_def (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (lam δ : ℝ) (u : SturmLiouville.EnergySpace Real.pi_pos α α) :
    IsWeakNonlinearSol α q₀ lam δ u =
      (∀ v : SturmLiouville.EnergySpace Real.pi_pos α α,
        SturmLiouville.slBilinForm Real.pi_pos α α q₀ u v =
          lam * ⟪SturmLiouville.energyValL Real.pi_pos α α u,
            SturmLiouville.energyValL Real.pi_pos α α v⟫_ℝ +
          δ * ∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun u x ^ 3 * energyFun v x) :=
  (rfl)

@[simp]
theorem isWeakNonlinearSol_iff (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (lam δ : ℝ) (u : SturmLiouville.EnergySpace Real.pi_pos α α) :
    IsWeakNonlinearSol α q₀ lam δ u ↔
      ∀ v : SturmLiouville.EnergySpace Real.pi_pos α α,
        SturmLiouville.slBilinForm Real.pi_pos α α q₀ u v =
          lam * ⟪SturmLiouville.energyValL Real.pi_pos α α u,
            SturmLiouville.energyValL Real.pi_pos α α v⟫_ℝ +
          δ * ∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun u x ^ 3 * energyFun v x := Iff.rfl

private lemma integrable_l2_mul_energyFun_prod {α : ℝ}
    (q : SturmLiouville.IntervalL2 0 Real.pi)
    (u v : SturmLiouville.EnergySpace Real.pi_pos α α) :
    MeasureTheory.Integrable (fun x ↦ q x * energyFun u x * energyFun v x)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  have hcont : Continuous (fun x ↦ energyFun u x * energyFun v x) :=
    (continuous_energyFun u).mul (continuous_energyFun v)
  have hbdd : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
      ‖energyFun u x * energyFun v x‖ ≤
        ‖SturmLiouville.energyRepL Real.pi_pos α α u‖ *
        ‖SturmLiouville.energyRepL Real.pi_pos α α v‖ :=
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by
        simpa only [energyFun_apply, Real.norm_eq_abs] using
          (SturmLiouville.energyRepL Real.pi_pos α α u).norm_coe_le_norm
            (Set.projIcc 0 Real.pi Real.pi_pos.le x))
        (by
        simpa only [energyFun_apply, Real.norm_eq_abs] using
          (SturmLiouville.energyRepL Real.pi_pos α α v).norm_coe_le_norm
            (Set.projIcc 0 Real.pi Real.pi_pos.le x))
        (abs_nonneg _) (norm_nonneg _)
  exact (((MeasureTheory.Lp.memLp q).integrable one_le_two).bdd_mul
    hcont.aestronglyMeasurable hbdd).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)

private lemma integrable_energyFun_cubic_prod {α : ℝ}
    (u v : SturmLiouville.EnergySpace Real.pi_pos α α) :
    MeasureTheory.Integrable (fun x ↦ energyFun u x ^ 3 * energyFun v x)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  have hcont : Continuous (fun x ↦ energyFun u x ^ 3 * energyFun v x) :=
    ((continuous_energyFun u).pow 3).mul (continuous_energyFun v)
  exact hcont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self

/-- Equivalence between `IsWeakNonlinearSol α q₀ lam δ u` and the linear weak eigenvalue equation
for the shifted potential `nonlinearShiftPotential α q₀ δ u`. -/
theorem isWeakNonlinearSol_iff_slBilinForm (α : ℝ) (q₀ : SturmLiouville.IntervalL2 0 Real.pi)
    (lam δ : ℝ) (u : SturmLiouville.EnergySpace Real.pi_pos α α) :
    IsWeakNonlinearSol α q₀ lam δ u ↔
      ∀ v : SturmLiouville.EnergySpace Real.pi_pos α α,
        SturmLiouville.slBilinForm Real.pi_pos α α
            (nonlinearShiftPotential α q₀ δ u) u v =
          lam * ⟪SturmLiouville.energyValL Real.pi_pos α α u,
            SturmLiouville.energyValL Real.pi_pos α α v⟫_ℝ := by
  have hdiff : ∀ v : SturmLiouville.EnergySpace Real.pi_pos α α,
      SturmLiouville.slBilinForm Real.pi_pos α α (nonlinearShiftPotential α q₀ δ u) u v =
        SturmLiouville.slBilinForm Real.pi_pos α α q₀ u v -
          δ * ∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun u x ^ 3 * energyFun v x := fun v ↦ by
    rw [SturmLiouville.slBilinForm_apply, SturmLiouville.slBilinForm_apply]
    have hpot :
        (∫ x in Set.Ioo (0 : ℝ) Real.pi,
            nonlinearShiftPotential α q₀ δ u x *
              SturmLiouville.energyRepL Real.pi_pos α α u
                (Set.projIcc 0 Real.pi Real.pi_pos.le x) *
              SturmLiouville.energyRepL Real.pi_pos α α v
                (Set.projIcc 0 Real.pi Real.pi_pos.le x)) =
          (∫ x in Set.Ioo (0 : ℝ) Real.pi,
              q₀ x * energyFun u x * energyFun v x) -
            δ * ∫ x in Set.Ioo (0 : ℝ) Real.pi, energyFun u x ^ 3 * energyFun v x := by
      have hcongr :
          (∫ x in Set.Ioo (0 : ℝ) Real.pi,
              nonlinearShiftPotential α q₀ δ u x *
                SturmLiouville.energyRepL Real.pi_pos α α u
                  (Set.projIcc 0 Real.pi Real.pi_pos.le x) *
                SturmLiouville.energyRepL Real.pi_pos α α v
                  (Set.projIcc 0 Real.pi Real.pi_pos.le x)) =
            ∫ x in Set.Ioo (0 : ℝ) Real.pi,
              (q₀ x * energyFun u x * energyFun v x -
                δ * (energyFun u x ^ 3 * energyFun v x)) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [nonlinearShiftPotential_ae α q₀ δ u] with x hx
        simp only [energyFun_apply] at hx ⊢
        rw [hx]
        ring
      rw [hcongr, MeasureTheory.integral_sub (integrable_l2_mul_energyFun_prod q₀ u v)
        ((integrable_energyFun_cubic_prod u v).const_mul δ),
        MeasureTheory.integral_const_mul]
    simp only [energyFun_apply, SturmLiouville.energyRepL_apply] at hpot ⊢
    linarith [hpot]
  rw [isWeakNonlinearSol_iff]
  constructor
  · intro h v
    rw [hdiff v, h v]
    ring
  · intro h v
    have hv := h v
    rw [hdiff v] at hv
    linarith

/-- `W^{2,2}(0, π)` elliptic regularity, separated boundary conditions, and Carathéodory ODE lift
for any weak solution `u` of `(NP_δ)`. -/
theorem exists_wkp_two_of_isWeakNonlinearSol {α : ℝ}
    {q₀ : SturmLiouville.IntervalL2 0 Real.pi} {lam δ : ℝ}
    {u : SturmLiouville.EnergySpace Real.pi_pos α α}
    (hu : IsWeakNonlinearSol α q₀ lam δ u) :
    ∃ w : TauCeti.Wkp MeasureTheory.volume (SturmLiouville.IntervalDomain 0 Real.pi) 2 2,
      TauCeti.Wkp.lowerOrder 1 w = (u : SturmLiouville.IntervalH1 0 Real.pi) ∧
      (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
        -(TauCeti.Wkp.iteratedGradient 1 w x 1) + q₀ x * TauCeti.Wkp.value 2 w x =
          lam * TauCeti.Wkp.value 2 w x + δ * TauCeti.Wkp.value 2 w x ^ 3) ∧
      (energyFun u 0 * Real.cos α +
        TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
          ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ * Real.sin α = 0) ∧
      (energyFun u Real.pi * Real.cos α +
        TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
          ⟨Real.pi, right_mem_Icc.2 Real.pi_pos.le⟩ * Real.sin α = 0) ∧
      SturmLiouville.IsSlOdeSolOn (nonlinearShiftPotential α q₀ δ u) lam (energyFun u)
        (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
          (Set.projIcc 0 Real.pi Real.pi_pos.le t)) 0 Real.pi := by
  have hlin := (isWeakNonlinearSol_iff_slBilinForm α q₀ lam δ u).mp hu
  obtain ⟨w, hw_lo, hw_pde, hw_lbc, hw_rbc⟩ :=
    SturmLiouville.exists_wkp_two_of_slBilinForm_eq Real.pi_pos α α
      (nonlinearShiftPotential α q₀ δ u)
      (lam • SturmLiouville.energyValL Real.pi_pos α α u) u
      (fun v ↦ by rw [real_inner_smul_left]; exact hlin v)
  have h_ode_pde : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
      -(TauCeti.Wkp.iteratedGradient 1 w x 1) +
        nonlinearShiftPotential α q₀ δ u x * TauCeti.Wkp.value 2 w x =
      lam * TauCeti.Wkp.value 2 w x := by
    filter_upwards [hw_pde, MeasureTheory.Lp.coeFn_smul lam
      (SturmLiouville.energyValL Real.pi_pos α α u)] with x hpde hsmul
    rw [hpde, hsmul, Pi.smul_apply, smul_eq_mul, ← TauCeti.Wkp.value_lowerOrder_one, hw_lo,
      SturmLiouville.energyValL_apply]
  have hq_int : MeasureTheory.IntegrableOn (nonlinearShiftPotential α q₀ δ u)
      (Set.Ioo (0 : ℝ) Real.pi) MeasureTheory.volume := by
    have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
      Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
    exact (MeasureTheory.Lp.memLp (nonlinearShiftPotential α q₀ δ u)).integrable one_le_two
  have hsol : SturmLiouville.IsSlOdeSolOn (nonlinearShiftPotential α q₀ δ u) lam
      (energyFun u)
      (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
        (Set.projIcc 0 Real.pi Real.pi_pos.le t)) 0 Real.pi := by
    have hraw := SturmLiouville.isSlOdeSolOn_of_wkp_two Real.pi_pos hq_int w h_ode_pde
    rw [hw_lo] at hraw
    have hfun : (fun t ↦ TauCeti.W1p.intervalRepresentativeL Real.pi_pos
        (u : SturmLiouville.IntervalH1 0 Real.pi)
        (Set.projIcc 0 Real.pi Real.pi_pos.le t)) = energyFun u := by
      ext t
      rw [energyFun_apply, SturmLiouville.energyRepL_apply]
    rwa [hfun] at hraw
  refine ⟨w, hw_lo, ?_, ?_, ?_, hsol⟩
  · have hw_val_ae : (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] energyFun u := by
      rw [← TauCeti.Wkp.value_lowerOrder_one, hw_lo, ← SturmLiouville.energyValL_apply]
      exact energyValL_ae_eq_energyFun u
    filter_upwards [h_ode_pde, nonlinearShiftPotential_ae α q₀ δ u, hw_val_ae] with x hpde hq hx
    rw [hq, hx] at hpde
    rw [hx]
    linarith
  · simpa only [energyFun_of_mem_Icc u (left_mem_Icc.2 Real.pi_pos.le)] using hw_lbc
  · simpa only [energyFun_of_mem_Icc u (right_mem_Icc.2 Real.pi_pos.le)] using hw_rbc

/-- Scaling `slEigvec α q k` by `c` produces a weak solution of `(NP_δ)` whenever
`q = q₀ - δ * c^2 * (φ_k(q))^2` in `L²(0, π)`. -/
theorem isWeakNonlinearSol_smul_slEigvec {α : ℝ}
    {q₀ qHat : SturmLiouville.IntervalL2 0 Real.pi} {k : ℕ} {lam δ c : ℝ}
    (hlam : slEigval α qHat k = lam)
    (hq : qHat = nonlinearShiftPotential α q₀ δ (c • slEigvec α qHat k)) :
    IsWeakNonlinearSol α q₀ lam δ (c • slEigvec α qHat k) := by
  rw [isWeakNonlinearSol_iff_slBilinForm, ← hq]
  intro v
  rw [map_smul, smul_apply, smul_eq_mul, map_smul, real_inner_smul_left]
  have heig := SturmLiouville.slBilinForm_eigvec Real.pi_pos α α qHat (k - 1) v
  rw [← slEigval_apply α qHat k, hlam, ← slEigvec_apply α qHat k] at heig
  rw [heig]
  ring

end InverseOptimizationAndNonlinearBVP

end Papers.arxiv_1809_00229

end
