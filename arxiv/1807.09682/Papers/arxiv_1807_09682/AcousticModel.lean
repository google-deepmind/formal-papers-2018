module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Daniel Appelo,
   "Wasserstein metric-driven Bayesian inversion with applications to signal processing",
   arXiv:1807.09682 (v3), https://arxiv.org/abs/1807.09682. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Poromechanics
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Two-Dimensional Acoustic Material Inversion Forward Model

This module formalizes the two-dimensional acoustic wave forward problem, Ricker wavelet source,
10-subdomain velocity parameterization, divergence-form wave operator, and acquisition geometry
from Section 5.3 of Motamed and Appelö (`arXiv:1807.09682v3`):

1. **Spatial domain and Ricker source**: the rectangular domain
   `acousticDomain = [-1, 1] × [-2, 0]`, boundary `acousticBoundary`, smooth oscillatory Ricker
   wavelet `rickerSource`, and 5 pairwise-disjoint square-supported sources `acousticSource`.
2. **10-subdomain wave speed**: the `5 × 2` tiling by closed boxes `acousticSubdomainBox` and open
   interiors `acousticSubdomainInterior`, column-major indexing `acousticSubdomainIndex`, and
   piecewise-constant velocity field `acousticWaveSpeed`.
3. **Divergence-form PDE operator**: `acousticWaveOp`, interior reduction to constant-speed
   d'Alembert/Laplacian wave operators, and global plane-wave solutions
   `acousticWaveOp_planeWave_eq_zero`.
4. **Acquisition geometry and time grid**: `N_r = 201` injective boundary receivers
   `acousticReceiver`, `N = 801` time levels `acousticTimeGrid` on `[0, 4]`, and
   `N_s * N_r = 1005` scalar source–receiver traces.

## Main declarations

* `Papers.arxiv_1807_09682.acousticDomain`, `acousticBoundary`, `rickerSource`,
  `acousticSourceSupport`, `acousticSource`, `acousticSourceCenter`.
* `Papers.arxiv_1807_09682.acousticSubdomainBox`, `acousticSubdomainInterior`,
  `acousticSubdomainIndex`, `acousticWaveSpeed`, `acousticTrueParam`.
* `Papers.arxiv_1807_09682.acousticWaveOp`, `acousticWaveOp_eq_of_eventuallyEq_const`,
  `acousticWaveOp_eq_on_interior`, `acousticWaveOp_planeWave_eq_zero`.
* `Papers.arxiv_1807_09682.acousticReceiver`, `acousticReceiver_injective`,
  `acousticTimeGrid`, `acousticTotalTraces`.

## Source correspondence

* Section 5.3 (lines 1210–1370 of `Revised_paper.tex`, `arXiv:1807.09682v3`): Eq. (14)
  (`\eqref{wave_2D}`), Ricker wavelet `F_s`, 10-subdomain wave speed `a(x; θ)`, `N_s = 5` sources,
  `N_r = 201` boundary receivers, and `N_s N_r = 1005` traces.
-/

public section

noncomputable section

namespace Papers.arxiv_1807_09682

open Set
open scoped Real InnerProductSpace

/-! ### Section 5.3: Two-Dimensional Acoustic Material Inversion -/

section Acoustic2D

/-- Computational domain `[-1, 1] × [-2, 0]` for the 2D acoustic material inversion problem. -/
@[expose] def acousticDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1) 1 ∧ x 1 ∈ Set.Icc (-2) 0}

/-- Boundary `∂D` of the rectangular acoustic domain `[-1, 1] × [-2, 0]`. -/
@[expose] def acousticBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ acousticDomain ∧ (x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -2 ∨ x 1 = 0)}

/-- Inclusion of `acousticBoundary` in `acousticDomain`. -/
theorem acousticBoundary_subset_domain : acousticBoundary ⊆ acousticDomain := fun _ hx ↦ hx.1

/-- Ricker wavelet temporal profile
`1000 * (1 - 20 * (t - 0.1) ^ 2) * exp (-10 * (t - 0.1) ^ 2)`. -/
@[expose] def rickerSource (t : ℝ) : ℝ :=
  1000 * (1 - 20 * (t - 0.1) ^ 2) * Real.exp (-10 * (t - 0.1) ^ 2)

/-- Unfolding equation for `rickerSource`. -/
theorem rickerSource_def (t : ℝ) :
    rickerSource t = 1000 * (1 - 20 * (t - 0.1) ^ 2) * Real.exp (-10 * (t - 0.1) ^ 2) := rfl

/-- Peak amplitude `rickerSource 0.1 = 1000` at `t = 0.1`. -/
@[simp] theorem rickerSource_at_peak : rickerSource 0.1 = 1000 := by simp [rickerSource]

/-- The Ricker wavelet is oscillatory (changes sign): positive at `t = 0.1` and negative at
`t = 0.5`. -/
theorem rickerSource_sign_change : 0 < rickerSource 0.1 ∧ rickerSource 0.5 < 0 := by
  refine ⟨by simp, ?_⟩
  rw [rickerSource_def]
  exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)

/-- Smoothness of `rickerSource` to any order `n : WithTop ℕ∞`. -/
theorem contDiff_rickerSource {n : WithTop ℕ∞} : ContDiff ℝ n rickerSource := by
  have hpoly : ContDiff ℝ n fun t : ℝ ↦ 1000 * (1 - 20 * (t - 0.1) ^ 2) :=
    contDiff_const.mul (contDiff_const.sub
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)))
  have hexp : ContDiff ℝ n fun t : ℝ ↦ Real.exp (-10 * (t - 0.1) ^ 2) :=
    Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  exact hpoly.mul hexp

/-- Square support `D_s` of side `0.08 × 0.08` centered at `center`. -/
@[expose] def acousticSourceSupport (center : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (center 0 - 0.04) (center 0 + 0.04) ∧
       x 1 ∈ Set.Icc (center 1 - 0.04) (center 1 + 0.04)}

/-- Localized Ricker source `F_s(t, x)` equal to `rickerSource t` on `D_s` and `0` elsewhere. -/
@[expose] def acousticSource (center : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical exact if x ∈ acousticSourceSupport center then rickerSource t else 0

/-- Evaluation of `acousticSource` inside its square support `acousticSourceSupport center`. -/
theorem acousticSource_eq_ricker_of_mem {center x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ acousticSourceSupport center) (t : ℝ) :
    acousticSource center t x = rickerSource t := by
  classical rw [acousticSource]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Vanishing of `acousticSource` outside its square support `acousticSourceSupport center`. -/
theorem acousticSource_eq_zero_of_not_mem {center x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ acousticSourceSupport center) (t : ℝ) :
    acousticSource center t x = 0 := by
  classical rw [acousticSource]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Number of point-localized Ricker sources `N_s = 5`. -/
@[expose] def acousticNumSources : ℕ := 5

/-- Centers `(-0.8 + 0.4 s, -0.2)` (`s : Fin 5`, 0-indexed) of the 5 acoustic sources. -/
@[expose] def acousticSourceCenter (s : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-0.8 + 0.4 * (s : ℝ), -0.2]

/-- Coordinates of the leftmost acoustic source center `s = 0` at `(-0.8, -0.2)`. -/
@[simp]
theorem acousticSourceCenter_zero :
    acousticSourceCenter 0 = WithLp.toLp 2 ![-0.8, -0.2] := by
  ext i; fin_cases i <;> simp [acousticSourceCenter]

/-- Coordinates of the rightmost acoustic source center `s = 4` at `(0.8, -0.2)`. -/
@[simp]
theorem acousticSourceCenter_last :
    acousticSourceCenter (Fin.last 4) = WithLp.toLp 2 ![0.8, -0.2] := by
  ext i; fin_cases i <;> simp [acousticSourceCenter]; norm_num

/-- Every acoustic source support `acousticSourceSupport (acousticSourceCenter s)` lies inside
`acousticDomain`. -/
theorem acousticSourceSupport_subset_domain (s : Fin 5) :
    acousticSourceSupport (acousticSourceCenter s) ⊆ acousticDomain := by
  intro x hx
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  have hs4 : (s : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ s.isLt
  simp only [acousticSourceSupport, acousticSourceCenter, mem_ofPred_eq, mem_Icc,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hx
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The five `0.08 × 0.08` acoustic source supports are pairwise disjoint. -/
theorem acousticSourceSupport_pairwise_disjoint :
    Pairwise fun s₁ s₂ ↦
      Disjoint (acousticSourceSupport (acousticSourceCenter s₁))
        (acousticSourceSupport (acousticSourceCenter s₂)) := by
  intro s₁ s₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [acousticSourceSupport, acousticSourceCenter, mem_ofPred_eq, mem_Icc,
    Matrix.cons_val_zero] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (s₁ : ℝ) + 1 ≤ (s₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have hstep : (s₂ : ℝ) + 1 ≤ (s₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

/-- Closed `0.4 × 1` subdomain box `(c, r)` (`c : Fin 5`, `r : Fin 2`) in `[-1, 1] × [-2, 0]`. -/
@[expose] def acousticSubdomainBox (c : Fin 5) (r : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1 + 0.4 * (c : ℝ)) (-1 + 0.4 * ((c : ℝ) + 1)) ∧
       x 1 ∈ if r = 0 then Set.Icc (-1) 0 else Set.Icc (-2) (-1)}

/-- Open interior of the `0.4 × 1` subdomain `(c, r)`. -/
@[expose] def acousticSubdomainInterior (c : Fin 5) (r : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (-1 + 0.4 * (c : ℝ)) (-1 + 0.4 * ((c : ℝ) + 1)) ∧
       x 1 ∈ if r = 0 then Set.Ioo (-1) 0 else Set.Ioo (-2) (-1)}

/-- Inclusion of each open subdomain interior in its closed subdomain box. -/
theorem acousticSubdomainInterior_subset_box (c : Fin 5) (r : Fin 2) :
    acousticSubdomainInterior c r ⊆ acousticSubdomainBox c r := by
  intro x hx; refine ⟨Ioo_subset_Icc_self hx.1, ?_⟩
  fin_cases r <;> exact Ioo_subset_Icc_self hx.2

/-- Inclusion of each closed subdomain box `(c, r)` in `acousticDomain`. -/
theorem acousticSubdomainBox_subset_domain (c : Fin 5) (r : Fin 2) :
    acousticSubdomainBox c r ⊆ acousticDomain := by
  intro x hx
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
  have hc4 : (c : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ c.isLt
  refine ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ?_⟩
  fin_cases r
  · exact ⟨by linarith [hx.2.1], hx.2.2⟩
  · exact ⟨hx.2.1, by linarith [hx.2.2]⟩

/-- The 10 open subdomain interiors `acousticSubdomainInterior c r` are pairwise disjoint. -/
theorem pairwise_disjoint_acousticSubdomainInterior :
    Pairwise fun p q : Fin 5 × Fin 2 ↦
      Disjoint (acousticSubdomainInterior p.1 p.2) (acousticSubdomainInterior q.1 q.2) := by
  rintro ⟨c₁, r₁⟩ ⟨c₂, r₂⟩ hne
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  by_cases hc : c₁ = c₂
  · subst hc
    have hr : r₁ ≠ r₂ := fun h ↦ hne (congrArg (Prod.mk c₁) h)
    fin_cases r₁ <;> fin_cases r₂
    · exact hr rfl
    · have h1 : -1 < x 1 := by simpa [acousticSubdomainInterior] using hx₁.2.1
      have h2 : x 1 < -1 := by simpa [acousticSubdomainInterior] using hx₂.2.2
      linarith
    · have h1 : x 1 < -1 := by simpa [acousticSubdomainInterior] using hx₁.2.2
      have h2 : -1 < x 1 := by simpa [acousticSubdomainInterior] using hx₂.2.1
      linarith
    · exact hr rfl
  · rcases lt_or_gt_of_ne hc with hlt | hgt
    · have hstep : (c₁ : ℝ) + 1 ≤ (c₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hx₁.1.2, hx₂.1.1]
    · have hstep : (c₂ : ℝ) + 1 ≤ (c₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hx₁.1.1, hx₂.1.2]

/-- Each subdomain interior `acousticSubdomainInterior c r` is open in `EuclideanSpace ℝ (Fin 2)`.
-/
theorem isOpen_acousticSubdomainInterior (c : Fin 5) (r : Fin 2) :
    IsOpen (acousticSubdomainInterior c r) := by
  have hp0 : IsOpen ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹'
      Set.Ioo (-1 + 0.4 * (c : ℝ)) (-1 + 0.4 * ((c : ℝ) + 1))) :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hp1 : IsOpen ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹'
      (if r = 0 then Set.Ioo (-1 : ℝ) 0 else Set.Ioo (-2 : ℝ) (-1))) := by
    refine IsOpen.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous ?_
    split_ifs <;> exact isOpen_Ioo
  exact hp0.inter hp1

/-- Horizontal column index `c ∈ Fin 5` partitioning `[-1, 1]` into 5 slabs of width `0.4`. -/
@[expose] def acousticColIndex (x₀ : ℝ) : Fin 5 := by
  classical
  exact if x₀ < -0.6 then 0
    else if x₀ < -0.2 then 1
    else if x₀ < 0.2 then 2
    else if x₀ < 0.6 then 3
    else 4

/-- Vertical row index `r ∈ Fin 2` partitioning `[-2, 0]` into top `[-1, 0]` (`0`) and bottom
`[-2, -1]` (`1`). -/
@[expose] def acousticRowIndex (x₁ : ℝ) : Fin 2 := by
  classical exact if -1 ≤ x₁ then 0 else 1

/-- Subdomain index `i ∈ Fin 10` mapping `(c, r)` via column-major numbering `2 * c + r`. -/
@[expose] def acousticSubdomainIndex (x : EuclideanSpace ℝ (Fin 2)) : Fin 10 :=
  ⟨2 * (acousticColIndex (x 0)).val + (acousticRowIndex (x 1)).val, by omega⟩

/-- The 10 closed subdomain boxes `acousticSubdomainBox c r` cover `acousticDomain`. -/
theorem iUnion_acousticSubdomainBox_eq_domain :
    (⋃ c : Fin 5, ⋃ r : Fin 2, acousticSubdomainBox c r) = acousticDomain := by
  ext x; simp only [mem_iUnion, acousticSubdomainBox, acousticDomain, mem_ofPred_eq, mem_Icc]
  refine ⟨fun ⟨c, r, hx⟩ ↦ acousticSubdomainBox_subset_domain c r hx, ?_⟩
  intro ⟨⟨hx0L, hx0R⟩, ⟨hx1L, hx1R⟩⟩
  refine ⟨acousticColIndex (x 0), acousticRowIndex (x 1), ?_, ?_⟩
  · classical rw [acousticColIndex]; split_ifs <;> norm_num <;> constructor <;> linarith
  · classical
    by_cases htop : -1 ≤ x 1
    · simp [acousticRowIndex, htop, hx1R]
    · have hlt : x 1 < -1 := lt_of_not_ge htop
      simp [acousticRowIndex, htop, hx1L, hlt.le]

/-- Inside the open subdomain `(c, r)`, `acousticSubdomainIndex x` equals `2 * c + r`. -/
theorem acousticSubdomainIndex_eq_of_mem_interior {c : Fin 5} {r : Fin 2}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ acousticSubdomainInterior c r) :
    acousticSubdomainIndex x = ⟨2 * c.val + r.val, by omega⟩ := by
  have hcol : acousticColIndex (x 0) = c := by
    classical rw [acousticColIndex]
    have hx0 := hx.1
    fin_cases c <;> simp only [mem_Ioo] at hx0 ⊢ <;> split_ifs <;> first | rfl | linarith
  have hrow : acousticRowIndex (x 1) = r := by
    classical rw [acousticRowIndex]
    have hx1 := hx.2
    fin_cases r
    · simp only [Fin.zero_eta, ↓reduceIte, mem_Ioo] at hx1
      split_ifs with h <;> first | rfl | exact absurd hx1.1.le h
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.mk_one, hne, ↓reduceIte, mem_Ioo] at hx1
      split_ifs with h <;> first | linarith [hx1.2] | rfl
  ext; simp [acousticSubdomainIndex, hcol, hrow]

/-- Piecewise-constant 10-subdomain wave speed `a(x; θ) = θ_i` in the 2D acoustic domain. -/
@[expose] def acousticWaveSpeed (θ : Fin 10 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  θ (acousticSubdomainIndex x)

/-- Unfolding equation for `acousticWaveSpeed`. -/
theorem acousticWaveSpeed_def (θ : Fin 10 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    acousticWaveSpeed θ x = θ (acousticSubdomainIndex x) := rfl

/-- Constant value of `acousticWaveSpeed θ` inside each open subdomain `(c, r)`. -/
theorem acousticWaveSpeed_eq_on_interior {c : Fin 5} {r : Fin 2} (θ : Fin 10 → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ acousticSubdomainInterior c r) :
    acousticWaveSpeed θ x = θ ⟨2 * c.val + r.val, by omega⟩ := by
  rw [acousticWaveSpeed_def, acousticSubdomainIndex_eq_of_mem_interior hx]

/-- Local constancy of `acousticWaveSpeed θ` in a neighborhood of any point inside `(c, r)`. -/
theorem acousticWaveSpeed_eventuallyEq_on_interior {c : Fin 5} {r : Fin 2} (θ : Fin 10 → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ acousticSubdomainInterior c r) :
    acousticWaveSpeed θ =ᶠ[nhds x] fun _ ↦ θ ⟨2 * c.val + r.val, by omega⟩ :=
  Filter.eventually_of_mem ((isOpen_acousticSubdomainInterior c r).mem_nhds hx)
    fun _ hy ↦ acousticWaveSpeed_eq_on_interior θ hy

/-- Verification of `acousticSubdomainIndex` at the four corners of `acousticDomain`. -/
theorem acousticSubdomainIndex_corners :
    acousticSubdomainIndex (WithLp.toLp 2 ![-1, 0]) = 0 ∧
      acousticSubdomainIndex (WithLp.toLp 2 ![-1, -2]) = 1 ∧
      acousticSubdomainIndex (WithLp.toLp 2 ![1, 0]) = 8 ∧
      acousticSubdomainIndex (WithLp.toLp 2 ![1, -2]) = 9 := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [acousticSubdomainIndex, acousticColIndex, acousticRowIndex] <;> norm_num

/-- True 10-subdomain velocity parameter vector `θ* = (3, 2, 3.5, 2.5, 4, 3, 4.5, 3.5, 5, 4)`. -/
@[expose] def acousticTrueParam : Fin 10 → ℝ := ![3, 2, 3.5, 2.5, 4, 3, 4.5, 3.5, 5, 4]

/-- Each entry of `acousticTrueParam` lies in the open prior box `(1, 6)`. -/
theorem acousticTrueParam_mem_prior (i : Fin 10) : acousticTrueParam i ∈ Set.Ioo 1 6 := by
  fin_cases i <;> simp [acousticTrueParam] <;> norm_num

/-- Bounds `[1, 6]` on `acousticWaveSpeed θ x` whenever `∀ i, θ i ∈ [1, 6]`. -/
theorem acousticWaveSpeed_bounds_of_mem_prior {θ : Fin 10 → ℝ}
    (hθ : ∀ i : Fin 10, θ i ∈ Set.Icc 1 6) (x : EuclideanSpace ℝ (Fin 2)) :
    acousticWaveSpeed θ x ∈ Set.Icc 1 6 :=
  hθ (acousticSubdomainIndex x)

/-- Uniform bounds `2 ≤ a(x; θ*) ≤ 5` for the true acoustic wave speed field. -/
theorem acousticWaveSpeed_true_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    2 ≤ acousticWaveSpeed acousticTrueParam x ∧ acousticWaveSpeed acousticTrueParam x ≤ 5 := by
  have : ∀ i : Fin 10, 2 ≤ acousticTrueParam i ∧ acousticTrueParam i ≤ 5 := by
    intro i; fin_cases i <;> simp [acousticTrueParam] <;> norm_num
  exact this (acousticSubdomainIndex x)

/-- Acoustic wave PDE operator `∂ₜ² u - ∇_x · (a(x)² ∇_x u)`. -/
@[expose] def acousticWaveOp (a : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun s ↦ deriv (fun r ↦ u r x) s) t -
    Elasticity.vectorDiv (fun y ↦ (a y) ^ 2 • gradient (u t) y) x

/-- Unfolding equation for `acousticWaveOp`. -/
theorem acousticWaveOp_def (a : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    acousticWaveOp a u t x =
      deriv (fun s ↦ deriv (fun r ↦ u r x) s) t -
        Elasticity.vectorDiv (fun y ↦ (a y) ^ 2 • gradient (u t) y) x := rfl

/-- The acoustic wave operator annihilates the zero field. -/
@[simp]
theorem acousticWaveOp_zero (a : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : acousticWaveOp a 0 t x = 0 := by
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin 2),
      gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ) y = 0 := fun y ↦ by simp [gradient]
  have h0 : HasFDerivAt (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) 0) x := by
    convert hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) x; simp
  have hdef : Matrix.deformationMatrix
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (a y) ^ 2 • gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ) y) x = 0 := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (a y) ^ 2 • gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ) y) = 0 := by
      funext y; simp [hgrad y]
    rw [hfun]; exact Matrix.deformationMatrix_eq_of_hasFDerivAt h0
  rw [acousticWaveOp_def]
  change deriv (fun s ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) s) t -
      Elasticity.vectorDiv (fun y ↦
        (a y) ^ 2 • gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ) y) x = 0
  rw [Elasticity.vectorDiv_def, hdef, Matrix.trace_zero]; simp

private lemma vectorDiv_const_smul {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hv : DifferentiableAt ℝ v x) (r : ℝ) :
    Elasticity.vectorDiv (fun y ↦ r • v y) x = r * Elasticity.vectorDiv v x := by
  have hv' : DifferentiableAt ℝ (fun y ↦ r • v y) x := hv.const_smul r
  rw [Elasticity.vectorDiv_eq_sum_fderiv hv', Elasticity.vectorDiv_eq_sum_fderiv hv,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ (r • v y) i) = fun y ↦ r * v y i := funext fun _ ↦ rfl
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hv.hasFDerivAt).differentiableAt
  rw [hi, fderiv_const_mul hvi, smul_apply, smul_eq_mul]

/-- On any neighborhood where `a` is locally constant equal to `c` and `∇(u t)` is differentiable
at `x`, `acousticWaveOp` reduces to `∂ₜ² u - c² Δu`. -/
theorem acousticWaveOp_eq_of_eventuallyEq_const {a : EuclideanSpace ℝ (Fin 2) → ℝ}
    {c : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (ha : a =ᶠ[nhds x] fun _ ↦ c) (hu : DifferentiableAt ℝ (gradient (u t)) x) :
    acousticWaveOp a u t x =
      deriv (fun s ↦ deriv (fun r ↦ u r x) s) t -
        c ^ 2 * Elasticity.vectorDiv (gradient (u t)) x := by
  have hev : (fun y ↦ (a y) ^ 2 • gradient (u t) y) =ᶠ[nhds x]
      fun y ↦ c ^ 2 • gradient (u t) y :=
    ha.mono fun y hy ↦ by simp only [hy]
  have hdef : Matrix.deformationMatrix (fun y ↦ (a y) ^ 2 • gradient (u t) y) x =
      Matrix.deformationMatrix (fun y ↦ c ^ 2 • gradient (u t) y) x := by
    rw [Matrix.deformationMatrix_def, Matrix.deformationMatrix_def, hev.fderiv_eq]
  rw [acousticWaveOp_def, Elasticity.vectorDiv_def, hdef, ← Elasticity.vectorDiv_def,
    vectorDiv_const_smul hu]

/-- Inside each open subdomain `(c, r)`, `acousticWaveOp (acousticWaveSpeed θ)` equals the
constant-coefficient wave operator with speed `θ ⟨2 * c + r, _⟩`. -/
theorem acousticWaveOp_eq_on_interior {c : Fin 5} {r : Fin 2} (θ : Fin 10 → ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ acousticSubdomainInterior c r) (hu : DifferentiableAt ℝ (gradient (u t)) x) :
    acousticWaveOp (acousticWaveSpeed θ) u t x =
      deriv (fun s ↦ deriv (fun r ↦ u r x) s) t -
        (θ ⟨2 * c.val + r.val, by omega⟩) ^ 2 * Elasticity.vectorDiv (gradient (u t)) x :=
  acousticWaveOp_eq_of_eventuallyEq_const (acousticWaveSpeed_eventuallyEq_on_interior θ hx) hu

private lemma hasDerivAt_planeWave {ϕ : ℝ → ℝ} (hϕ : Differentiable ℝ ϕ) (c t z : ℝ) :
    HasDerivAt (fun s ↦ ϕ (z - c * s)) (-c * deriv ϕ (z - c * t)) t := by
  have harg : HasDerivAt (fun s ↦ z - c * s) (-c) t := by
    simpa only [sub_eq_add_neg, zero_add, mul_one] using
      (hasDerivAt_const t z).fun_sub ((hasDerivAt_id' t).const_mul c)
  simpa only [Function.comp_def, mul_comm] using (hϕ (z - c * t)).hasDerivAt.comp t harg

private lemma second_deriv_planeWave {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ 2 ϕ) (c t z : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ ϕ (z - c * r)) s) t =
      c ^ 2 * deriv (deriv ϕ) (z - c * t) := by
  have h1 := hϕ.differentiable two_ne_zero
  have h2 := hϕ.differentiable_deriv_two
  have hfun : (fun s ↦ deriv (fun r ↦ ϕ (z - c * r)) s) = fun s ↦ -c * deriv ϕ (z - c * s) :=
    funext fun s ↦ (hasDerivAt_planeWave h1 c s z).deriv
  rw [hfun, ((hasDerivAt_planeWave h2 c t z).const_mul (-c)).deriv]; ring

/-- Plane-wave solution of the constant-coefficient 2D acoustic wave operator: for any `C²`
profile `ϕ : ℝ → ℝ` and unit propagation direction `ξ` (`‖ξ‖ = 1`),
`u(t, x) = ϕ(⟪ξ, x⟫ - c t)` satisfies `acousticWaveOp (fun _ ↦ c) u t x = 0` everywhere. -/
theorem acousticWaveOp_planeWave_eq_zero {c : ℝ} {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ 2 ϕ)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    acousticWaveOp (fun _ ↦ c) (fun s y ↦ ϕ (⟪ξ, y⟫_ℝ - c * s)) t x = 0 := by
  have hϕ1 := hϕ.differentiable two_ne_zero
  have hϕ2 := hϕ.differentiable_deriv_two
  have ht2 := second_deriv_planeWave hϕ c t ⟪ξ, x⟫_ℝ
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin 2),
      gradient (fun z ↦ ϕ (⟪ξ, z⟫_ℝ - c * t)) y = deriv ϕ (⟪ξ, y⟫_ℝ - c * t) • ξ := by
    intro y
    have hdual : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, z⟫_ℝ - c * t)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ξ) y :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ξ).hasFDerivAt.sub_const (c * t)
    have hf : HasFDerivAt (fun z ↦ ϕ (⟪ξ, z⟫_ℝ - c * t))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (deriv ϕ (⟪ξ, y⟫_ℝ - c * t) • ξ)) y := by
      simpa only [Function.comp_def, map_smul] using
        (hϕ1 (⟪ξ, y⟫_ℝ - c * t)).hasDerivAt.comp_hasFDerivAt y hdual
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hf.hasGradientAt.gradient
  have hgrad_diff : DifferentiableAt ℝ (gradient fun z ↦ ϕ (⟪ξ, z⟫_ℝ - c * t)) x := by
    rw [funext hgrad]
    have harg : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, y⟫_ℝ - c * t) x :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ξ).differentiableAt).sub_const _
    exact (hϕ2.differentiableAt.comp x harg).smul_const ξ
  have hlap : Elasticity.vectorDiv (gradient fun z ↦ ϕ (⟪ξ, z⟫_ℝ - c * t)) x =
      deriv (deriv ϕ) (⟪ξ, x⟫_ℝ - c * t) := by
    rw [Elasticity.vectorDiv_eq_sum_fderiv hgrad_diff]; simp_rw [hgrad]
    have hcoord : ∀ i : Fin 2,
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ deriv ϕ (⟪ξ, y⟫_ℝ - c * t) * ξ i) x
          (EuclideanSpace.single i (1 : ℝ)) =
          deriv (deriv ϕ) (⟪ξ, x⟫_ℝ - c * t) * (ξ i) ^ 2 := by
      intro i
      have hdual : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, z⟫_ℝ - c * t)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ξ) x :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ξ).hasFDerivAt.sub_const (c * t)
      have hcomp : HasFDerivAt (fun y ↦ deriv ϕ (⟪ξ, y⟫_ℝ - c * t))
          (deriv (deriv ϕ) (⟪ξ, x⟫_ℝ - c * t) •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ξ) x := by
        simpa only [Function.comp_def] using
          (hϕ2 (⟪ξ, x⟫_ℝ - c * t)).hasDerivAt.comp_hasFDerivAt x hdual
      rw [(hcomp.mul_const (ξ i)).fderiv]
      simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_right, RCLike.conj_to_real]
      ring
    simp_rw [PiLp.smul_apply, smul_eq_mul, hcoord, ← Finset.mul_sum]
    have hnorm : ∑ i : Fin 2, (ξ i) ^ 2 = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq ξ; rw [hξ, one_pow] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq.symm
    rw [hnorm, mul_one]
  change acousticWaveOp (fun _ ↦ c) (fun s y ↦ ϕ (⟪ξ, y⟫_ℝ - c * s)) t x = 0
  rw [acousticWaveOp_eq_of_eventuallyEq_const Filter.EventuallyEq.rfl hgrad_diff,
    ht2, hlap, sub_self]

/-- Number of boundary receivers `N_r = 201` on the acoustic domain boundary: 101 on `x₁ = 0`
(`Δx₀ = 0.02`), 50 on `x₀ = -1` (`x₁ < 0`, `Δx₁ = 0.04`), and 50 on `x₀ = 1` (`x₁ < 0`,
`Δx₁ = 0.04`). -/
@[expose] def acousticNumReceivers : ℕ := 201

/-- Boundary receiver coordinates `x_r` (`r : Fin 201`, 0-indexed) on top (`0 ≤ r < 101`), left
(`101 ≤ r < 151`), and right (`151 ≤ r < 201`) faces of `acousticDomain`, avoiding duplicate
corners. -/
@[expose] def acousticReceiver (r : Fin 201) : EuclideanSpace ℝ (Fin 2) :=
  if r.val < 101 then WithLp.toLp 2 ![-1 + 0.02 * (r : ℝ), 0]
  else if r.val < 151 then WithLp.toLp 2 ![-1, -2 + 0.04 * ((r.val - 101 : ℕ) : ℝ)]
  else WithLp.toLp 2 ![1, -2 + 0.04 * ((r.val - 151 : ℕ) : ℝ)]

/-- Unfolding equation for `acousticReceiver`. -/
theorem acousticReceiver_def (r : Fin 201) :
    acousticReceiver r =
      if r.val < 101 then WithLp.toLp 2 ![-1 + 0.02 * (r : ℝ), 0]
      else if r.val < 151 then WithLp.toLp 2 ![-1, -2 + 0.04 * ((r.val - 101 : ℕ) : ℝ)]
      else WithLp.toLp 2 ![1, -2 + 0.04 * ((r.val - 151 : ℕ) : ℝ)] := rfl

/-- Endpoint coordinates of the top, left, and right boundary blocks in `acousticReceiver`. -/
theorem acousticReceiver_corners :
    acousticReceiver 0 = WithLp.toLp 2 ![-1, 0] ∧
      acousticReceiver ⟨100, by omega⟩ = WithLp.toLp 2 ![1, 0] ∧
      acousticReceiver ⟨101, by omega⟩ = WithLp.toLp 2 ![-1, -2] ∧
      acousticReceiver ⟨150, by omega⟩ = WithLp.toLp 2 ![-1, -0.04] ∧
      acousticReceiver ⟨151, by omega⟩ = WithLp.toLp 2 ![1, -2] ∧
      acousticReceiver ⟨200, by omega⟩ = WithLp.toLp 2 ![1, -0.04] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [acousticReceiver]
  · ext i; fin_cases i <;> simp [acousticReceiver]; norm_num
  · ext i; fin_cases i <;> simp [acousticReceiver]
  · ext i; fin_cases i <;> simp [acousticReceiver]; norm_num
  · ext i; fin_cases i <;> simp [acousticReceiver]
  · ext i; fin_cases i <;> simp [acousticReceiver]; norm_num

/-- Every boundary receiver `acousticReceiver r` lies on `acousticBoundary`. -/
theorem acousticReceiver_mem_boundary (r : Fin 201) :
    acousticReceiver r ∈ acousticBoundary := by
  dsimp only [acousticBoundary, acousticDomain, mem_ofPred_eq, mem_Icc]
  rw [acousticReceiver_def]
  split_ifs with htop hleft
  · have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    have hr100 : (r : ℝ) ≤ 100 := by exact_mod_cast Nat.le_of_lt_succ htop
    refine ⟨⟨?_, ?_⟩, Or.inr (Or.inr (Or.inr rfl))⟩
    · change (-1 : ℝ) ≤ -1 + 0.02 * (r : ℝ) ∧ -1 + 0.02 * (r : ℝ) ≤ 1; constructor <;> linarith
    · change (-2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0; norm_num
  · have hk0 : (0 : ℝ) ≤ ((r.val - 101 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk49_nat : r.val - 101 ≤ 49 := by omega
    have hk49 : ((r.val - 101 : ℕ) : ℝ) ≤ 49 := by exact_mod_cast hk49_nat
    refine ⟨⟨?_, ?_⟩, Or.inl rfl⟩
    · change (-1 : ℝ) ≤ -1 ∧ (-1 : ℝ) ≤ 1; norm_num
    · change (-2 : ℝ) ≤ -2 + 0.04 * ((r.val - 101 : ℕ) : ℝ) ∧
        -2 + 0.04 * ((r.val - 101 : ℕ) : ℝ) ≤ 0
      constructor <;> linarith
  · have hk0 : (0 : ℝ) ≤ ((r.val - 151 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk49_nat : r.val - 151 ≤ 49 := by have := r.isLt; omega
    have hk49 : ((r.val - 151 : ℕ) : ℝ) ≤ 49 := by exact_mod_cast hk49_nat
    refine ⟨⟨?_, ?_⟩, Or.inr (Or.inl rfl)⟩
    · change (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1; norm_num
    · change (-2 : ℝ) ≤ -2 + 0.04 * ((r.val - 151 : ℕ) : ℝ) ∧
        -2 + 0.04 * ((r.val - 151 : ℕ) : ℝ) ≤ 0
      constructor <;> linarith

/-- Every boundary receiver `acousticReceiver r` lies in `acousticDomain`. -/
theorem acousticReceiver_mem_domain (r : Fin 201) : acousticReceiver r ∈ acousticDomain :=
  acousticBoundary_subset_domain (acousticReceiver_mem_boundary r)

private lemma acousticReceiver_injective_of_le {r₁ r₂ : Fin 201} (hle : r₁.val ≤ r₂.val)
    (h : acousticReceiver r₁ = acousticReceiver r₂) : r₁ = r₂ := by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  rw [acousticReceiver_def, acousticReceiver_def] at h0 h1
  have hc02 : (0.02 : ℝ) = 1 / 50 := by norm_num
  have hc04 : (0.04 : ℝ) = 1 / 25 := by norm_num
  by_cases ht₁ : r₁.val < 101
  · by_cases ht₂ : r₂.val < 101
    · simp only [ht₁, ht₂, ↓reduceIte] at h0
      change -1 + 0.02 * (r₁ : ℝ) = -1 + 0.02 * (r₂ : ℝ) at h0
      rw [hc02] at h0
      have hcast : (r₁ : ℝ) = (r₂ : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective hcast)
    · exfalso; simp only [ht₁, ht₂, ↓reduceIte] at h1
      split_ifs at h1 with hl₂
      · have hk49_nat : r₂.val - 101 ≤ 49 := by omega
        have hk49 : ((r₂.val - 101 : ℕ) : ℝ) ≤ 49 := by exact_mod_cast hk49_nat
        change (0 : ℝ) = -2 + 0.04 * ((r₂.val - 101 : ℕ) : ℝ) at h1; linarith
      · have hk49_nat : r₂.val - 151 ≤ 49 := by have := r₂.isLt; omega
        have hk49 : ((r₂.val - 151 : ℕ) : ℝ) ≤ 49 := by exact_mod_cast hk49_nat
        change (0 : ℝ) = -2 + 0.04 * ((r₂.val - 151 : ℕ) : ℝ) at h1; linarith
  · have ht₂ : ¬ r₂.val < 101 := by omega
    by_cases hl₁ : r₁.val < 151
    · by_cases hl₂ : r₂.val < 151
      · simp only [ht₁, ht₂, hl₁, hl₂, ↓reduceIte] at h1
        change -2 + 0.04 * ((r₁.val - 101 : ℕ) : ℝ) =
          -2 + 0.04 * ((r₂.val - 101 : ℕ) : ℝ) at h1
        rw [hc04] at h1
        have hcast : ((r₁.val - 101 : ℕ) : ℝ) = ((r₂.val - 101 : ℕ) : ℝ) := by linarith
        have hsub : r₁.val - 101 = r₂.val - 101 := Nat.cast_injective hcast
        exact Fin.ext (by omega)
      · exfalso; simp only [ht₁, ht₂, hl₁, hl₂, ↓reduceIte] at h0
        change (-1 : ℝ) = 1 at h0; norm_num at h0
    · have hl₂ : ¬ r₂.val < 151 := by omega
      simp only [ht₁, ht₂, hl₁, hl₂, ↓reduceIte] at h1
      change -2 + 0.04 * ((r₁.val - 151 : ℕ) : ℝ) =
        -2 + 0.04 * ((r₂.val - 151 : ℕ) : ℝ) at h1
      rw [hc04] at h1
      have hcast : ((r₁.val - 151 : ℕ) : ℝ) = ((r₂.val - 151 : ℕ) : ℝ) := by linarith
      have hsub : r₁.val - 151 = r₂.val - 151 := Nat.cast_injective hcast
      exact Fin.ext (by omega)

/-- All 201 receiver locations in `acousticReceiver` are pairwise distinct (top corners `(-1, 0)`
and `(1, 0)` appear only in the surface block `r < 101`). -/
theorem acousticReceiver_injective : Function.Injective acousticReceiver := by
  intro r₁ r₂ h
  rcases le_total r₁.val r₂.val with hle | hle
  · exact acousticReceiver_injective_of_le hle h
  · exact (acousticReceiver_injective_of_le hle h.symm).symm

/-- Final observation horizon `T = 4` in Section 5.3. -/
@[expose] def acousticFinalTime : ℝ := 4

/-- Number of discrete time levels `N = 801` in Section 5.3. -/
@[expose] def acousticNumTimeSteps : ℕ := 801

/-- Time step `Δt = T / (N - 1) = 0.005` in Section 5.3. -/
@[expose] def acousticTimeStep : ℝ := acousticFinalTime / ((acousticNumTimeSteps : ℝ) - 1)

/-- Numerical value `acousticTimeStep = 0.005`. -/
theorem acousticTimeStep_eq : acousticTimeStep = 0.005 := by
  rw [acousticTimeStep, acousticFinalTime, acousticNumTimeSteps]; norm_num

/-- Discrete time grid `t_k = k * Δt` (`k : Fin 801`, 0-indexed) over `[0, 4]`. -/
@[expose] def acousticTimeGrid (k : Fin 801) : ℝ := (k : ℝ) * acousticTimeStep

/-- Initial time node `acousticTimeGrid 0 = 0`. -/
@[simp] theorem acousticTimeGrid_zero : acousticTimeGrid 0 = 0 := by simp [acousticTimeGrid]

/-- Final time node `acousticTimeGrid 800 = 4`. -/
@[simp] theorem acousticTimeGrid_last : acousticTimeGrid (Fin.last 800) = 4 := by
  simp [acousticTimeGrid, acousticTimeStep_eq]; norm_num

/-- Strict monotonicity of the discrete time grid `acousticTimeGrid`. -/
theorem acousticTimeGrid_strictMono : StrictMono acousticTimeGrid := by
  intro i j hij; rw [acousticTimeGrid, acousticTimeGrid, acousticTimeStep_eq]
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; linarith

/-- Every discrete time level `acousticTimeGrid k` lies in `[0, acousticFinalTime]`. -/
theorem acousticTimeGrid_mem_Icc (k : Fin 801) :
    acousticTimeGrid k ∈ Set.Icc 0 acousticFinalTime := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk800 : (k : ℝ) ≤ 800 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  rw [acousticTimeGrid, acousticTimeStep_eq, acousticFinalTime]
  exact ⟨by linarith, by linarith⟩

/-- Total number of source–receiver trace signals `N_s * N_r = 5 * 201 = 1005`. -/
@[expose] def acousticTotalTraces : ℕ := acousticNumSources * acousticNumReceivers

/-- Numerical count `acousticTotalTraces = 1005`. -/
theorem acousticTotalTraces_eq : acousticTotalTraces = 1005 := rfl

/-- Cardinality of the source–receiver trace index set `Fin 5 × Fin 201`. -/
theorem card_acousticTraces_eq :
    Fintype.card (Fin acousticNumSources × Fin acousticNumReceivers) = acousticTotalTraces := by
  simp [acousticTotalTraces]

end Acoustic2D

end Papers.arxiv_1807_09682

end

end
