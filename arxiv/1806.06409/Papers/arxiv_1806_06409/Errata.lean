module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo J. Díaz, Sebastián A. Pérez,
   "Hénon-like families and blender-horseshoes at non-transverse heterodimensional cycles",
   arXiv:1806.06409v1, https://arxiv.org/abs/1806.06409, DOI:
   https://doi.org/10.1142/S0218127419300064. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_1806_06409.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Verified Counterexamples for Compiled-Source Discrepancies

Self-contained counterexamples on the canonical carriers of `Defs.lean` documenting four
compiled-source discrepancies in Díaz–Pérez, *Hénon-like families and blender-horseshoes at
non-transverse heterodimensional cycles* (`arXiv:1806.06409v1`).

## Main declarations

* `printedBlenderRestrictions`, `counterexample_blenderRestrictions`: explicit valid transition
  coefficients for every `ε ∈ (0, 1)` satisfying the printed restriction using `ς₁ ς₅ ς₂⁻¹` while
  violating `SatisfiesBlenderRestrictions` and the semiconjugacy identity with `Θ`.
* `tildeRho2`, `hatH2Printed`, `remCross`, `counterexample_omitted_cross_term`: smooth
  second-order remainder `u ↦ u 0 * u 2` whose printed quadratic subtraction vanishes identically
  and whose rescaled iterates diverge, violating both the `O(σ_P⁻ᵐ σ_Q⁻ⁿ)` bound and convergence.
* `remCubic`, `irrational_spectralExponent_two_one_third`,
  `mem_spectralSet_counterexample_cubic`, `counterexample_cubic_term_general`,
  `counterexample_cubic_term`: smooth cubic remainder `u ↦ (u 0)³` with vanishing second
  derivative at `0` whose rescaled iterates diverge whenever `λ_Q σ_Q > 1`, witnessed at an
  explicit point in `spectralSet` with irrational spectral exponent.
* `counterexample_neutralDynamics_sign`, `counterexample_reduction_bound_sign`: explicit
  counterexamples to the printed sign conventions in the sojourn-time Diophantine estimate and the
  resulting exponential upper bound.
* `printedCubeV`, `not_disjoint_printedCubeV_ball_ptXTilde`,
  `not_disjoint_printedCubeV_ball_ptYTilde`, `rotY_ptYTilde_ne`, `printedAlphaP`,
  `not_continuousAt_printedAlphaP_zero`, `not_contDiff_printedAlphaP`: overlap of `[-8, 8]³` with
  balls around `X̃` and `Ỹ`, non-fixity of `Ỹ` under `rotY`, and jump discontinuity at `θ = 0` of
  the floor-based rotation parameter.

## Source correspondence

* Note 1: Section 2.2 (Eq. (2.3), Remark 2.2, Corollary 1) and Section 9 (Lemma 9.1).
* Note 2: Section 6.3 (Eqs. (6.6)–(6.7)), Section 7 (Lemma 7.1, Eq. (7.12)), and
  Section 8 (Claim 8.4).
* Note 3: Section 6.1 (Lemma 6.1) and Section 8 (Claim 8.4, Eq. (8.3)).
* Note 4: Section 5 (Eq. (5.2), Remark 5.1) and Section 6.2 (Eq. (6.3)).
-/

public section

open Set Function Filter Asymptotics
open scoped ContDiff Topology

namespace Papers.arxiv_1806_06409

/-! ### Discrepancy 1: Printed Blender Restrictions (`ς₁ ς₅ ς₂⁻¹` vs `ς₁ ς₄ ς₂⁻¹`) -/

/-- The blender-restriction condition as printed in the source, placing `ς₁ ς₅ ς₂⁻¹` rather than
`ς₁ ς₄ ς₂⁻¹` in the fourth coordinate of `blenderOpenSet ε`. -/
def printedBlenderRestrictions (ε ξ μ : ℝ) (c : EndomorphismCoeffs) : Prop :=
  c.s1 * c.s2 * c.s5 ≠ 0 ∧
    (ξ, μ, c.s1 ^ 2 * c.s3 * c.s2⁻¹, c.s1 * c.s5 * c.s2⁻¹) ∈ blenderOpenSet ε

@[simp] lemma printedBlenderRestrictions_iff (ε ξ μ : ℝ) (c : EndomorphismCoeffs) :
    printedBlenderRestrictions ε ξ μ c ↔
      c.s1 * c.s2 * c.s5 ≠ 0 ∧
        (ξ, μ, c.s1 ^ 2 * c.s3 * c.s2⁻¹, c.s1 * c.s5 * c.s2⁻¹) ∈ blenderOpenSet ε :=
  Iff.rfl

/-- For every `ε ∈ (0, 1)`, there exist valid transition coefficients satisfying the sign
compatibility condition and `printedBlenderRestrictions` at `ξ = 1185 / 1000`, `μ = -19 / 2` that
fail `SatisfiesBlenderRestrictions` and fail the semiconjugacy relation for `Θ` with fourth
parameter `ς₁ ς₅ ς₂⁻¹`. -/
theorem counterexample_blenderRestrictions :
    ∀ ε ∈ Ioo (0 : ℝ) 1,
      ∃ (q : TransitionCoeffsQP) (p : TransitionCoeffsPQ),
        0 < q.γ₃ * (p.a₃ - p.a₂) ∧
        printedBlenderRestrictions ε (1185 / 1000) (-19 / 2)
          (limitCoeffs (1185 / 1000) q p) ∧
        ¬ SatisfiesBlenderRestrictions ε (1185 / 1000) (-19 / 2)
          (limitCoeffs (1185 / 1000) q p) ∧
        let c := limitCoeffs (1185 / 1000) q p
        ∃ pt : EuclideanSpace ℝ (Fin 3),
          thetaConj c (-19 / 2,
              henonG (1185 / 1000) (-19 / 2)
                (c.s1 ^ 2 * c.s3 * c.s2⁻¹) (c.s1 * c.s5 * c.s2⁻¹) pt) ≠
            ((thetaConj c (-19 / 2, pt)).1,
              endomorphismE (1185 / 1000) (thetaConj c (-19 / 2, pt)).1 c
                (thetaConj c (-19 / 2, pt)).2) := by
  intro ε ⟨hε0, hε1⟩
  let q : TransitionCoeffsQP :=
    { α₁ := 1, α₂ := 0, α₃ := 0, β₂ := 1, γ₃ := 1, hNonDeg := by norm_num }
  let p : TransitionCoeffsPQ :=
    { a₁ := 0, a₂ := 0, a₃ := 1, b₁ := 1, b₂ := 0, b₃ := 1, b₄ := 1,
      c₁ := 0, c₂ := ε / 4, c₃ := ε / 4, hc := rfl,
      hNonDeg := by positivity }
  refine ⟨q, p, by norm_num [q, p], ?_, ?_, ?_⟩
  · have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs1 : (limitCoeffs (1185 / 1000) q p).s1 = 1 / Real.sqrt 2 := by
      simp [q, p]
    have hs2 : (limitCoeffs (1185 / 1000) q p).s2 = 1 := by
      simp [q, p]
    have hs3 : (limitCoeffs (1185 / 1000) q p).s3 = 0 := by
      simp [q, p]
    have hs5 : (limitCoeffs (1185 / 1000) q p).s5 = (ε / 2) / Real.sqrt 2 := by
      simp [q, p]; ring
    have hprod : (limitCoeffs (1185 / 1000) q p).s1 *
        (limitCoeffs (1185 / 1000) q p).s5 *
        (limitCoeffs (1185 / 1000) q p).s2⁻¹ = ε / 4 := by
      rw [hs1, hs2, hs5]
      field_simp [hsqrt2_ne]
      rw [hsqrt2]; ring
    rw [printedBlenderRestrictions_iff, mem_blenderOpenSet]
    refine ⟨?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · rw [hs1, hs2, hs5]; positivity
    · rw [hs3]; simp [hε0]
    · rw [hprod]; exact ⟨by linarith, by linarith⟩
  · intro hsat
    rw [satisfiesBlenderRestrictions_iff, mem_blenderOpenSet] at hsat
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs1 : (limitCoeffs (1185 / 1000) q p).s1 = 1 / Real.sqrt 2 := by
      simp [q, p]
    have hs2 : (limitCoeffs (1185 / 1000) q p).s2 = 1 := by
      simp [q, p]
    have hs4 : (limitCoeffs (1185 / 1000) q p).s4 = (1185 / 1000 : ℝ) * Real.sqrt 2 := by
      simp [q, p]
    have hval : (limitCoeffs (1185 / 1000) q p).s1 *
        (limitCoeffs (1185 / 1000) q p).s4 *
        (limitCoeffs (1185 / 1000) q p).s2⁻¹ = 1185 / 1000 := by
      rw [hs1, hs2, hs4]
      field_simp [hsqrt2_ne]
    have hlt := hsat.2.2.2.2.2
    rw [hval] at hlt
    linarith
  · dsimp only
    refine ⟨vec3 0 1 1, fun heq ↦ ?_⟩
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs1 : (limitCoeffs (1185 / 1000) q p).s1 = 1 / Real.sqrt 2 := by
      simp [q, p]
    have hs2 : (limitCoeffs (1185 / 1000) q p).s2 = 1 := by
      simp [q, p]
    have hs3 : (limitCoeffs (1185 / 1000) q p).s3 = 0 := by
      simp [q, p]
    have hs4 : (limitCoeffs (1185 / 1000) q p).s4 = (1185 / 1000 : ℝ) * Real.sqrt 2 := by
      simp [q, p]
    have hs5 : (limitCoeffs (1185 / 1000) q p).s5 = (ε / 2) / Real.sqrt 2 := by
      simp [q, p]; ring
    have hcoord := congrArg (fun x : ℝ × EuclideanSpace ℝ (Fin 3) ↦ x.2 1) heq
    simp only [thetaConj_def, henonG_apply_one, endomorphismE_apply_one,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two, hs1, hs2, hs3, hs4, hs5] at hcoord
    have h1 : (1 / Real.sqrt 2) * ((ε / 2) / Real.sqrt 2) = ε / 4 := by
      field_simp [hsqrt2_ne]; rw [hsqrt2]; ring
    have h2 : (1185 / 1000 : ℝ) * Real.sqrt 2 * (1 / Real.sqrt 2) = 1185 / 1000 := by
      field_simp [hsqrt2_ne]
    have hcoord' : (-19 / 2 : ℝ) + 1 + ε / 4 = (-19 / 2 : ℝ) + 1 + 1185 / 1000 := by
      linarith [hcoord, h1, h2]
    linarith

/-! ### Discrepancy 2: Omitted Cross-Term and Cubic Remainders -/

/-- The printed quadratic correction `ρ̃₂(c, s)` containing only the diagonal `∂_{xx}` and
`∂_{zz}` second partial derivatives at the origin, without the `∂_{xz}` cross-term. -/
noncomputable def tildeRho2 (H : EuclideanSpace ℝ (Fin 3) → ℝ) (c s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 H 0 ![vec3 1 0 0, vec3 1 0 0]) * (c - s) ^ 2 +
    (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 H 0 ![vec3 0 0 1, vec3 0 0 1]) * (s + c) ^ 2

lemma tildeRho2_def (H : EuclideanSpace ℝ (Fin 3) → ℝ) (c s : ℝ) :
    tildeRho2 H c s =
      (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 H 0 ![vec3 1 0 0, vec3 1 0 0]) * (c - s) ^ 2 +
        (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 H 0 ![vec3 0 0 1, vec3 0 0 1]) * (s + c) ^ 2 := by
  rfl

/-- The printed subtracted remainder `Ĥ₂` evaluated at the base point
`λ_Q^n (c - s, 0, c + s)`. -/
noncomputable def hatH2Printed (H : EuclideanSpace ℝ (Fin 3) → ℝ) (lamQ : ℝ) (n : ℕ)
    (c s : ℝ) : ℝ :=
  H (vec3 (lamQ ^ n * (c - s)) 0 (lamQ ^ n * (c + s))) -
    lamQ ^ (2 * n) * tildeRho2 H c s

lemma hatH2Printed_def (H : EuclideanSpace ℝ (Fin 3) → ℝ) (lamQ : ℝ) (n : ℕ) (c s : ℝ) :
    hatH2Printed H lamQ n c s =
      H (vec3 (lamQ ^ n * (c - s)) 0 (lamQ ^ n * (c + s))) -
        lamQ ^ (2 * n) * tildeRho2 H c s := by
  rfl

/-- Bilinear cross-term remainder `H̃₂(x, y, z) = x z`. -/
def remCross (u : EuclideanSpace ℝ (Fin 3)) : ℝ := u 0 * u 2

@[simp] lemma remCross_apply (u : EuclideanSpace ℝ (Fin 3)) : remCross u = u 0 * u 2 := by rfl

/-- `remCross` is `C^∞`. -/
theorem contDiff_remCross : ContDiff ℝ ∞ remCross :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

private noncomputable def remCrossHessian :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))

private lemma hasFDerivAt_remCross (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt remCross (remCrossHessian u) u := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := u)
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [remCrossHessian])

/-- `remCross` vanishes to order two at the origin. -/
theorem isOrderTwoAtZero_remCross : IsOrderTwoAtZero remCross := by
  rw [isOrderTwoAtZero_iff]
  refine ⟨by simp, ?_⟩
  rw [(hasFDerivAt_remCross 0).fderiv, map_zero]

/-- The printed diagonal quadratic correction `tildeRho2` vanishes identically on `remCross`. -/
theorem tildeRho2_remCross (c s : ℝ) : tildeRho2 remCross c s = 0 := by
  have hfderiv : fderiv ℝ remCross = ⇑remCrossHessian :=
    funext fun u ↦ (hasFDerivAt_remCross u).fderiv
  have hfderiv2 : fderiv ℝ (fderiv ℝ remCross) 0 = remCrossHessian := by
    rw [hfderiv]
    exact remCrossHessian.hasFDerivAt.fderiv
  have hxx : iteratedFDeriv ℝ 2 remCross 0 ![vec3 1 0 0, vec3 1 0 0] = 0 := by
    rw [iteratedFDeriv_two_apply, hfderiv2]
    simp [remCrossHessian]
  have hzz : iteratedFDeriv ℝ 2 remCross 0 ![vec3 0 0 1, vec3 0 0 1] = 0 := by
    rw [iteratedFDeriv_two_apply, hfderiv2]
    simp [remCrossHessian]
  rw [tildeRho2_def, hxx, hzz]
  ring

private lemma tendsto_mul_atTop_of_pos_limit {a b : ℕ → ℝ} {A : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hA : 0 < A) (hb : Tendsto b atTop atTop) :
    Tendsto (fun k ↦ a k * b k) atTop atTop :=
  Filter.Tendsto.pos_mul_atTop hA ha hb

/-- For any spectral quadruple, any `L > 0`, and any sequences with `n_k → ∞`, `c_k → 0`,
`s_k → 1`, and `σ_P^{m_k} λ_Q^{n_k} → L`, the rescaled printed remainder for `remCross` diverges
in absolute value and fails to be `O(σ_P^{-m_k} σ_Q^{-n_k})`. -/
theorem counterexample_omitted_cross_term
    {lamP σP lamQ σQ L : ℝ} (hS : (lamP, σP, lamQ, σQ) ∈ spectralSet) (hL : 0 < L)
    {m n : ℕ → ℕ} {c s : ℕ → ℝ}
    (hn : Tendsto n atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 1))
    (hprod : Tendsto (fun k ↦ σP ^ m k * lamQ ^ n k) atTop (𝓝 L)) :
    Tendsto (fun k ↦
        |σP ^ (2 * m k) * σQ ^ n k * hatH2Printed remCross lamQ (n k) (c k) (s k)|)
      atTop atTop ∧
    ¬ ((fun k ↦ σP ^ m k * hatH2Printed remCross lamQ (n k) (c k) (s k)) =O[atTop]
        (fun k ↦ σP ^ (-(m k : ℤ)) * σQ ^ (-(n k : ℤ)))) := by
  rw [mem_spectralSet] at hS
  rcases hS with ⟨_, _, hσP, hlamQ0, _, hσQ, _, _⟩
  have hσP0 : 0 < σP := by linarith
  have hσQ0 : 0 < σQ := by linarith
  have hrew : ∀ k,
      |σP ^ (2 * m k) * σQ ^ n k * hatH2Printed remCross lamQ (n k) (c k) (s k)| =
        ((σP ^ m k * lamQ ^ n k) ^ 2 * |c k ^ 2 - s k ^ 2|) * σQ ^ n k := by
    intro k
    rw [hatH2Printed_def, tildeRho2_remCross, mul_zero, sub_zero, remCross_apply,
      vec3_apply_zero, vec3_apply_two]
    have hmul : σP ^ (2 * m k) * σQ ^ n k *
        (lamQ ^ n k * (c k - s k) * (lamQ ^ n k * (c k + s k))) =
        ((σP ^ m k * lamQ ^ n k) ^ 2 * (c k ^ 2 - s k ^ 2)) * σQ ^ n k := by
      rw [pow_mul', mul_pow]
      ring
    rw [hmul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (pow_pos hσQ0 (n k))]
  have hfactor : Tendsto (fun k ↦ (σP ^ m k * lamQ ^ n k) ^ 2 * |c k ^ 2 - s k ^ 2|)
      atTop (𝓝 (L ^ 2)) := by
    have h1 : Tendsto (fun k ↦ (σP ^ m k * lamQ ^ n k) ^ 2) atTop (𝓝 (L ^ 2)) :=
      hprod.pow 2
    have h2 : Tendsto (fun k ↦ |c k ^ 2 - s k ^ 2|) atTop (𝓝 1) := by
      have hsub : Tendsto (fun k ↦ c k ^ 2 - s k ^ 2) atTop (𝓝 (0 ^ 2 - 1 ^ 2)) :=
        (hc.pow 2).sub (hs.pow 2)
      simpa using hsub.abs
    simpa using h1.mul h2
  have hpow : Tendsto (fun k ↦ σQ ^ n k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hσQ).comp hn
  have hdiv : Tendsto (fun k ↦
      |σP ^ (2 * m k) * σQ ^ n k * hatH2Printed remCross lamQ (n k) (c k) (s k)|)
      atTop atTop := by
    simpa only [hrew] using tendsto_mul_atTop_of_pos_limit hfactor (sq_pos_of_pos hL) hpow
  refine ⟨hdiv, fun hO ↦ ?_⟩
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  have hle : ∀ᶠ k in atTop,
      |σP ^ (2 * m k) * σQ ^ n k * hatH2Printed remCross lamQ (n k) (c k) (s k)| ≤ C := by
    filter_upwards [hC] with k hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hk
    have hpos : 0 < σP ^ m k * σQ ^ n k := mul_pos (pow_pos hσP0 _) (pow_pos hσQ0 _)
    have hmul_le := mul_le_mul_of_nonneg_left hk hpos.le
    have hlhs : σP ^ m k * σQ ^ n k *
        |σP ^ m k * hatH2Printed remCross lamQ (n k) (c k) (s k)| =
        |σP ^ (2 * m k) * σQ ^ n k * hatH2Printed remCross lamQ (n k) (c k) (s k)| := by
      rw [← abs_of_pos hpos, ← abs_mul]
      congr 1
      rw [two_mul, pow_add]
      ring
    have hrhs : σP ^ m k * σQ ^ n k * (C * |σP ^ (-(m k : ℤ)) * σQ ^ (-(n k : ℤ))|) = C := by
      have hzpos : 0 < σP ^ (-(m k : ℤ)) * σQ ^ (-(n k : ℤ)) :=
        mul_pos (zpow_pos hσP0 _) (zpow_pos hσQ0 _)
      rw [abs_of_pos hzpos, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have h1 : σP ^ m k ≠ 0 := (pow_pos hσP0 _).ne'
      have h2 : σQ ^ n k ≠ 0 := (pow_pos hσQ0 _).ne'
      field_simp [h1, h2]
    linarith
  have hgt : ∀ᶠ k in atTop,
      C < |σP ^ (2 * m k) * σQ ^ n k * hatH2Printed remCross lamQ (n k) (c k) (s k)| :=
    hdiv.eventually_gt_atTop C
  rcases (hle.and hgt).exists with ⟨k, hk1, hk2⟩
  linarith

/-- Cubic remainder `H̃₂(x, y, z) = x³`. -/
def remCubic (u : EuclideanSpace ℝ (Fin 3)) : ℝ := u 0 ^ 3

@[simp] lemma remCubic_apply (u : EuclideanSpace ℝ (Fin 3)) : remCubic u = u 0 ^ 3 := by rfl

/-- `remCubic` is `C^∞`. -/
theorem contDiff_remCubic : ContDiff ℝ ∞ remCubic :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 3

private lemma hasFDerivAt_remCubic (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt remCubic ((3 * u 0 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) u := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.pow 3 (x := u)
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)

/-- `remCubic` vanishes to order two at the origin. -/
theorem isOrderTwoAtZero_remCubic : IsOrderTwoAtZero remCubic := by
  rw [isOrderTwoAtZero_iff]
  refine ⟨by simp, ?_⟩
  rw [(hasFDerivAt_remCubic 0).fderiv]
  simp

/-- The second Fréchet derivative of `remCubic` vanishes identically at the origin. -/
theorem iteratedFDeriv_two_remCubic_zero : iteratedFDeriv ℝ 2 remCubic 0 = 0 := by
  have hfderiv : fderiv ℝ remCubic =
      fun u : EuclideanSpace ℝ (Fin 3) ↦
        (3 * u 0 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :=
    funext fun u ↦ (hasFDerivAt_remCubic u).fderiv
  have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ 3 * u 0 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.pow 2 (x := 0)).const_mul 3
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hfderiv2 : fderiv ℝ (fderiv ℝ remCubic) 0 = 0 := by
    rw [hfderiv]
    exact (hsq.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))).congr_fderiv
      (by simp) |>.fderiv
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i; fin_cases i <;> rfl
  rw [hv, iteratedFDeriv_two_apply, hfderiv2]
  simp

/-- The spectral exponent `log(3) / log(2)` is irrational. -/
theorem irrational_spectralExponent_two_one_third :
    Irrational (spectralExponent 2 (1 / 3)) := by
  rw [spectralExponent_def, one_div, inv_inv]
  rintro ⟨q, hq⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    rw [hq]; exact div_pos hlog3 hlog2
  have hq_rat_pos : (0 : ℚ) < q := by exact_mod_cast hq_pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_rat_pos
  have hden_pos : 0 < q.den := q.den_pos
  set a : ℕ := q.num.natAbs
  set b : ℕ := q.den
  have ha_pos : 0 < a := Int.natAbs_pos.mpr hnum_pos.ne'
  have hq_cast : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def]
    have hnum_eq : (q.num : ℝ) = (a : ℝ) := by
      have : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
      exact_mod_cast this.symm
    rw [hnum_eq]
  have hmul : (b : ℝ) * Real.log 3 = (a : ℝ) * Real.log 2 := by
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have h1 : (a : ℝ) / (b : ℝ) = Real.log 3 / Real.log 2 := hq_cast ▸ hq
    field_simp [hb_ne, hlog2.ne'] at h1
    linarith
  have hlog_eq : Real.log ((3 : ℝ) ^ b) = Real.log ((2 : ℝ) ^ a) := by
    rw [Real.log_pow, Real.log_pow, hmul]
  have hreal_eq : ((3 : ℝ) ^ b) = ((2 : ℝ) ^ a) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) hlog_eq
  have hnat_eq : 3 ^ b = 2 ^ a := by exact_mod_cast hreal_eq
  have hdvd : 2 ∣ 3 ^ b := by
    rw [hnat_eq]
    exact dvd_pow_self 2 ha_pos.ne'
  have hdvd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
  omega

/-- Explicit quadruple in `spectralSet` with `1 < λ_Q σ_Q` and irrational spectral exponent. -/
theorem mem_spectralSet_counterexample_cubic :
    (1 / (10 : ℝ) ^ 10, (2 : ℝ), (1 / 3 : ℝ), (4 : ℝ)) ∈ spectralSet ∧
      1 < (1 / 3 : ℝ) * 4 ∧
      Irrational (spectralExponent 2 (1 / 3)) := by
  refine ⟨?_, by norm_num, irrational_spectralExponent_two_one_third⟩
  rw [mem_spectralSet]
  have hsqrt : (1 / (10 : ℝ) ^ 10) ^ ((1 : ℝ) / 2) = 1 / (10 : ℝ) ^ 5 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    norm_num
  have hη : 1 < spectralExponent 2 (1 / 3) := by
    rw [spectralExponent_def, one_div, inv_inv,
      one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hbase_pos : 0 < (1 / (10 : ℝ) ^ 10) ^ ((1 : ℝ) / 2) * 2 := by
    rw [hsqrt]; norm_num
  have hbase_lt : (1 / (10 : ℝ) ^ 10) ^ ((1 : ℝ) / 2) * 2 < 1 := by
    rw [hsqrt]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    mul_pos (Real.rpow_pos_of_pos hbase_pos _) (by norm_num), ?_⟩
  have hrpow_lt : ((1 / (10 : ℝ) ^ 10) ^ ((1 : ℝ) / 2) * 2) ^ spectralExponent 2 (1 / 3) <
      ((1 / (10 : ℝ) ^ 10) ^ ((1 : ℝ) / 2) * 2) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt hbase_pos hbase_lt hη
  rw [Real.rpow_one, hsqrt] at hrpow_lt
  linarith

/-- Whenever `1 < λ_Q σ_Q`, the rescaled cubic remainder `remCubic` diverges in absolute value
along every sequence with `n_k → ∞`, `c_k → 0`, `s_k → 1`, and `σ_P^{m_k} λ_Q^{n_k} → L > 0`. -/
theorem counterexample_cubic_term_general
    {lamP σP lamQ σQ L : ℝ} (hS : (lamP, σP, lamQ, σQ) ∈ spectralSet)
    (hprodQ : 1 < lamQ * σQ) (hL : 0 < L)
    {m n : ℕ → ℕ} {c s : ℕ → ℝ}
    (hn : Tendsto n atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 1))
    (hprod : Tendsto (fun k ↦ σP ^ m k * lamQ ^ n k) atTop (𝓝 L)) :
    Tendsto (fun k ↦
        |σP ^ (2 * m k) * σQ ^ n k *
          remCubic (vec3 (lamQ ^ n k * (c k - s k)) 0 (lamQ ^ n k * (c k + s k)))|)
      atTop atTop := by
  rw [mem_spectralSet] at hS
  rcases hS with ⟨_, _, _, hlamQ0, _, hσQ, _, _⟩
  have hlamσ_pos : 0 < lamQ * σQ := mul_pos hlamQ0 (by linarith)
  have hrew : ∀ k,
      |σP ^ (2 * m k) * σQ ^ n k *
          remCubic (vec3 (lamQ ^ n k * (c k - s k)) 0 (lamQ ^ n k * (c k + s k)))| =
        ((σP ^ m k * lamQ ^ n k) ^ 2 * |c k - s k| ^ 3) * (lamQ * σQ) ^ n k := by
    intro k
    rw [remCubic_apply, vec3_apply_zero]
    have hmul : σP ^ (2 * m k) * σQ ^ n k * (lamQ ^ n k * (c k - s k)) ^ 3 =
        ((σP ^ m k * lamQ ^ n k) ^ 2 * (c k - s k) ^ 3) * (lamQ * σQ) ^ n k := by
      rw [pow_mul', mul_pow, mul_pow, mul_pow]
      ring
    rw [hmul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow,
      abs_of_pos (pow_pos hlamσ_pos (n k))]
  have hfactor : Tendsto (fun k ↦ (σP ^ m k * lamQ ^ n k) ^ 2 * |c k - s k| ^ 3)
      atTop (𝓝 (L ^ 2)) := by
    have h1 : Tendsto (fun k ↦ (σP ^ m k * lamQ ^ n k) ^ 2) atTop (𝓝 (L ^ 2)) :=
      hprod.pow 2
    have h2 : Tendsto (fun k ↦ |c k - s k| ^ 3) atTop (𝓝 1) := by
      have hsub : Tendsto (fun k ↦ c k - s k) atTop (𝓝 (0 - 1)) := hc.sub hs
      simpa using (hsub.abs).pow 3
    simpa using h1.mul h2
  have hpow : Tendsto (fun k ↦ (lamQ * σQ) ^ n k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hprodQ).comp hn
  simpa only [hrew] using tendsto_mul_atTop_of_pos_limit hfactor (sq_pos_of_pos hL) hpow

/-- Specialization of `counterexample_cubic_term_general` to the explicit spectral quadruple
`(1 / 10¹⁰, 2, 1 / 3, 4) ∈ spectralSet` with irrational spectral exponent. -/
theorem counterexample_cubic_term {L : ℝ} (hL : 0 < L)
    {m n : ℕ → ℕ} {c s : ℕ → ℝ}
    (hn : Tendsto n atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 1))
    (hprod : Tendsto (fun k ↦ (2 : ℝ) ^ m k * (1 / 3 : ℝ) ^ n k) atTop (𝓝 L)) :
    Tendsto (fun k ↦
        |(2 : ℝ) ^ (2 * m k) * (4 : ℝ) ^ n k *
          remCubic (vec3 ((1 / 3 : ℝ) ^ n k * (c k - s k)) 0
            ((1 / 3 : ℝ) ^ n k * (c k + s k)))|)
      atTop atTop :=
  counterexample_cubic_term_general mem_spectralSet_counterexample_cubic.1
    mem_spectralSet_counterexample_cubic.2.1 hL hn hc hs hprod

/-! ### Discrepancy 3: Sign Conventions in the Sojourn-Time Estimate and Bound -/

/-- With `σ = 2`, `λ = 1 / 3` (irrational spectral exponent), `τ = 4`, `ξ = 1`, and `ε = 1 / 2`,
no natural numbers `m, n` satisfy both `|τ σ^m λ^n - ξ| < ε` and `|m - n η - η̃| < 1`. -/
theorem counterexample_neutralDynamics_sign :
    Irrational (spectralExponent 2 (1 / 3)) ∧
    ∀ m n : ℕ,
      ¬ (|4 * (2 : ℝ) ^ m * (1 / 3 : ℝ) ^ n - 1| < 1 / 2 ∧
        |(m : ℝ) - n * spectralExponent 2 (1 / 3) -
          Real.log (4 * (1 : ℝ)⁻¹) / Real.log 2| < 1) := by
  refine ⟨irrational_spectralExponent_two_one_third, fun m n ⟨happrox, hdiff⟩ ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hetatilde : Real.log (4 * (1 : ℝ)⁻¹) / Real.log 2 = 2 := by
    have h4 : (4 * (1 : ℝ)⁻¹ : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    field_simp [hlog2.ne']
    norm_num
  have hupper : 4 * (2 : ℝ) ^ m * (1 / 3 : ℝ) ^ n < 3 / 2 := by
    linarith [(abs_lt.mp happrox).2]
  have hlt_half : (2 : ℝ) ^ m * (1 / 3 : ℝ) ^ n < (2 : ℝ)⁻¹ := by
    linarith
  have hlog_lt : Real.log ((2 : ℝ) ^ m * (1 / 3 : ℝ) ^ n) < Real.log ((2 : ℝ)⁻¹) :=
    Real.log_lt_log (by positivity) hlt_half
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    one_div, Real.log_inv, Real.log_inv] at hlog_lt
  have hdiv_lt : (m : ℝ) - n * spectralExponent 2 (1 / 3) < -1 := by
    rw [spectralExponent_def, one_div, inv_inv]
    have h1 : ((m : ℝ) - n * (Real.log 3 / Real.log 2)) * Real.log 2 < (-1) * Real.log 2 := by
      have heq : ((m : ℝ) - n * (Real.log 3 / Real.log 2)) * Real.log 2 =
          (m : ℝ) * Real.log 2 + (n : ℝ) * -Real.log 3 := by
        field_simp [hlog2.ne']
        ring
      linarith
    exact lt_of_mul_lt_mul_right h1 hlog2.le
  rw [hetatilde] at hdiff
  linarith [(abs_lt.mp hdiff).1]

/-- Explicit counterexample to the printed upper bound in `cl.reduction`: at
`(λ_P, σ_P, λ_Q, σ_Q) = (1 / 100, 2, 1 / 2, 3 / 2) ∈ spectralSet`, `τ = 4`, `ξ = 1`, `m = 1`,
and `n = 3`, the corrected Diophantine relation holds exactly while the printed bound fails. -/
theorem counterexample_reduction_bound_sign :
    let lamP : ℝ := 1 / 100
    let σP : ℝ := 2
    let lamQ : ℝ := 1 / 2
    let σQ : ℝ := 3 / 2
    let τ : ℝ := 4
    let ξ : ℝ := 1
    let η : ℝ := spectralExponent σP lamQ
    let ηTilde : ℝ := Real.log (τ * ξ⁻¹) / Real.log σP
    let m : ℕ := 1
    let n : ℕ := 3
    (lamP, σP, lamQ, σQ) ∈ spectralSet ∧
      |τ * σP ^ m * lamQ ^ n - ξ| < 1 / 2 ∧
      |(m : ℝ) - n * η + ηTilde| < 1 ∧
      ¬ (lamP ^ m * σP ^ (2 * m) * σQ ^ (2 * n) <
          ((lamP ^ ((1 : ℝ) / 2) * σP) ^ (2 * (1 + ηTilde))) *
            (((lamP ^ ((1 : ℝ) / 2) * σP) ^ η * σQ) ^ n) ^ 2) := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη : spectralExponent 2 (1 / 2) = 1 := by
    rw [spectralExponent_def, one_div, inv_inv, div_self hlog2.ne']
  have hηTilde : Real.log ((4 : ℝ) * (1 : ℝ)⁻¹) / Real.log 2 = 2 := by
    have h4 : (4 * (1 : ℝ)⁻¹ : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    field_simp [hlog2.ne']
    norm_num
  have hsqrt : (1 / 100 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 10 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_spectralSet, hη, hsqrt, Real.rpow_one]
    norm_num
  · norm_num
  · rw [hη, hηTilde]
    norm_num
  · rw [hη, hηTilde, hsqrt, Real.rpow_one]
    have hpow6 : ((1 / 10 : ℝ) * 2) ^ (2 * (1 + (2 : ℝ))) = ((1 / 5 : ℝ) ^ (6 : ℕ)) := by
      have hexp : (2 * (1 + (2 : ℝ))) = ((6 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      norm_num
    rw [hpow6]
    norm_num

/-! ### Discrepancy 4: Neighborhood Overlap and Floor Discontinuity -/

/-- The closed cube `[-8, 8]³ ⊆ ℝ³` printed as the support region `V_P` / `V_Q`. -/
def printedCubeV : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i : Fin 3, p i ∈ Icc (-8 : ℝ) 8}

@[simp] lemma mem_printedCubeV {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ printedCubeV ↔ ∀ i : Fin 3, p i ∈ Icc (-8 : ℝ) 8 :=
  Iff.rfl

/-- The heteroclinic image point `X̃ = (1, 0, 0)` belongs to `printedCubeV`. -/
theorem ptXTilde_mem_printedCubeV : ptXTilde ∈ printedCubeV := by
  intro i
  fin_cases i
  · simp; norm_num
  · simp
  · simp

/-- The tangency image point `Ỹ = (1, 0, 1)` belongs to `printedCubeV`. -/
theorem ptYTilde_mem_printedCubeV : ptYTilde ∈ printedCubeV := by
  intro i
  fin_cases i
  · simp; norm_num
  · simp
  · simp; norm_num

/-- For every `ρ > 0`, `printedCubeV` is not disjoint from `Metric.ball ptXTilde ρ`. -/
theorem not_disjoint_printedCubeV_ball_ptXTilde {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ Disjoint printedCubeV (Metric.ball ptXTilde ρ) :=
  fun h ↦ Set.disjoint_left.mp h ptXTilde_mem_printedCubeV (Metric.mem_ball_self hρ)

/-- For every `ρ > 0`, `printedCubeV` is not disjoint from `Metric.ball ptYTilde ρ`. -/
theorem not_disjoint_printedCubeV_ball_ptYTilde {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ Disjoint printedCubeV (Metric.ball ptYTilde ρ) :=
  fun h ↦ Set.disjoint_left.mp h ptYTilde_mem_printedCubeV (Metric.mem_ball_self hρ)

/-- For every `β ∈ (0, 1 / 2)`, the rotation `rotY β` does not fix `Ỹ = (1, 0, 1)`. -/
theorem rotY_ptYTilde_ne {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) (1 / 2)) :
    rotY β ptYTilde ≠ ptYTilde := by
  intro heq
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) heq
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heq
  simp only [rotY_apply, ptYTilde_zero, ptYTilde_two, vec3_apply_zero, vec3_apply_two,
    mul_one] at h0 h2
  have hsin_zero : Real.sin (2 * Real.pi * β) = 0 := by linarith
  have hsin_pos : 0 < Real.sin (2 * Real.pi * β) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hβ.1])
      (by nlinarith [Real.pi_pos, hβ.2])
  linarith

/-- The floor-based rotation parameter `α_P(θ)` as printed in Section 6.2. -/
noncomputable def printedAlphaP (m : ℕ) (ζ θ : ℝ) : ℝ :=
  (1 / (2 * Real.pi * m)) *
    (Real.pi / 4 - 2 * Real.pi * m * θ + 2 * Real.pi * (⌊(m : ℝ) * θ⌋ : ℝ) + ζ)

lemma printedAlphaP_def (m : ℕ) (ζ θ : ℝ) :
    printedAlphaP m ζ θ =
      (1 / (2 * Real.pi * m)) *
        (Real.pi / 4 - 2 * Real.pi * m * θ + 2 * Real.pi * (⌊(m : ℝ) * θ⌋ : ℝ) + ζ) := by
  rfl

/-- For every `m > 0` and every `ζ : ℝ`, `printedAlphaP m ζ` has a jump discontinuity of size
`1 / m` at `θ = 0` and is therefore not continuous at `0`. -/
theorem not_continuousAt_printedAlphaP_zero {m : ℕ} (hm : 0 < m) (ζ : ℝ) :
    ¬ ContinuousAt (printedAlphaP m ζ) 0 := by
  intro hcont
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  let θ : ℕ → ℝ := fun k ↦ -((2 * (m : ℝ) * ((k : ℝ) + 1))⁻¹)
  have hθ_tendsto : Tendsto θ atTop (𝓝 0) := by
    have hdenom : Tendsto (fun k : ℕ ↦ 2 * (m : ℝ) * ((k : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [θ] using (tendsto_inv_atTop_zero.comp hdenom).neg
  have hlim1 : Tendsto (fun k ↦ printedAlphaP m ζ (θ k)) atTop (𝓝 (printedAlphaP m ζ 0)) :=
    hcont.tendsto.comp hθ_tendsto
  have hfloor : ∀ k : ℕ, ⌊(m : ℝ) * θ k⌋ = -1 := by
    intro k
    rw [Int.floor_eq_iff]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hprod : (m : ℝ) * θ k = -((2 * ((k : ℝ) + 1))⁻¹) := by
      dsimp only [θ]
      field_simp [hm_pos.ne', hk_pos.ne']
    rw [hprod]
    constructor
    · have h1 : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv : (2 * ((k : ℝ) + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      push_cast
      linarith
    · push_cast
      have hpos : (0 : ℝ) < (2 * ((k : ℝ) + 1))⁻¹ := by positivity
      linarith
  have hval : ∀ k : ℕ,
      printedAlphaP m ζ (θ k) = printedAlphaP m ζ 0 - θ k - (m : ℝ)⁻¹ := by
    intro k
    rw [printedAlphaP_def, printedAlphaP_def, hfloor k]
    simp only [mul_zero, Int.floor_zero, Int.cast_zero, Int.cast_neg, Int.cast_one]
    field_simp [hpi_ne, hm_pos.ne']
    ring
  have hlim2 : Tendsto (fun k ↦ printedAlphaP m ζ (θ k)) atTop
      (𝓝 (printedAlphaP m ζ 0 - 0 - (m : ℝ)⁻¹)) := by
    simp only [hval]
    exact (tendsto_const_nhds.sub hθ_tendsto).sub tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim1 hlim2
  have hinv_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr hm_pos
  linarith

/-- Consequently, `printedAlphaP m ζ` is not `C^∞` for any `m > 0` and `ζ : ℝ`. -/
theorem not_contDiff_printedAlphaP {m : ℕ} (hm : 0 < m) (ζ : ℝ) :
    ¬ ContDiff ℝ ∞ (printedAlphaP m ζ) :=
  fun h ↦ not_continuousAt_printedAlphaP_zero hm ζ h.continuous.continuousAt

end Papers.arxiv_1806_06409
