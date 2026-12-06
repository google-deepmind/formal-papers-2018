module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amritam Das, Sachin Shivakumar, Siep
   Weiland, Matthew Peet, "Representation and Stability Analysis of PDE-ODE Coupled Systems",
   arXiv:1812.07186, https://arxiv.org/abs/1812.07186. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Spectral
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Hilbert-Space Lyapunov Stability Criterion for Strongly Continuous Semigroups

Proves the quadratic Lyapunov stability theorem (Theorem 1 / Curtain–Zwart Theorem 5.1.3) for a
strongly continuous semigroup `S` on a real Hilbert space `X`: if there exist a bounded linear
operator `P : X →L[ℝ] X` and constants `α, β, γ > 0` such that `α ‖x‖² ≤ ⟪x, P x⟫ ≤ β ‖x‖²` on `X`
and `⟪x, P (A x)⟫ + ⟪A x, P x⟫ ≤ -γ ‖x‖²` on `S.domain`, then `S` satisfies an explicit
exponential growth bound and is uniformly exponentially stable.

## Main declarations

- `hasGrowthBound_of_lyapunov`: explicit exponential growth bound
  `S.HasGrowthBound (-(γ / (2 * β))) (max 1 (Real.sqrt (β / α)))`.
- `isUniformlyExponentiallyStable_of_lyapunov`: uniform exponential stability
  `S.IsUniformlyExponentiallyStable` from a coercive quadratic Lyapunov functional (Theorem 1).

## Source correspondence

- Theorem 1 (Eq. (13)): Lyapunov stability theorem for `\bar{\mathbf{A}}`
  generating a strongly continuous semigroup on `X`.
-/

namespace Papers.arxiv_1812_07186

open TauCeti.Semigroups Set Filter
open scoped InnerProductSpace

public section

/-- Quantitative exponential growth bound derived from a quadratic Lyapunov functional on a real
Hilbert space (Curtain–Zwart Theorem 5.1.3 / Theorem 1). -/
theorem hasGrowthBound_of_lyapunov {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (S : StronglyContinuousSemigroup X) (P : X →L[ℝ] X)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hbounds : ∀ x : X, α * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ ∧ ⟪x, P x⟫_ℝ ≤ β * ‖x‖ ^ 2)
    (hderiv : ∀ x : S.domain,
      ⟪(x : X), P (S.generator ⟨(x : X), by rw [S.generator_domain]; exact x.property⟩)⟫_ℝ +
        ⟪S.generator ⟨(x : X), by rw [S.generator_domain]; exact x.property⟩, P (x : X)⟫_ℝ ≤
          -γ * ‖(x : X)‖ ^ 2) :
    S.HasGrowthBound (-(γ / (2 * β))) (max 1 (Real.sqrt (β / α))) := by
  set M := max 1 (Real.sqrt (β / α))
  set ω := -(γ / (2 * β))
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM_sqrt : Real.sqrt (β / α) ≤ M := le_max_right 1 _
  have hdom_bound : ∀ (x : S.domain) (t : ℝ), 0 ≤ t →
      ‖S.realOperator t (x : X)‖ ≤ M * Real.exp (ω * t) * ‖(x : X)‖ := by
    intro x t ht
    let u : ℝ → X := fun s ↦ S.realOperator s (x : X)
    let V : ℝ → ℝ := fun s ↦ ⟪u s, P (u s)⟫_ℝ
    let g : ℝ → ℝ := fun s ↦ Real.exp ((γ / β) * s) * V s
    have hV_deriv : ∀ s : ℝ, 0 ≤ s →
        HasDerivWithinAt V
          (⟪u s, P (S.generator ⟨u s, by
              rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩)⟫_ℝ +
            ⟪S.generator ⟨u s, by
              rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩, P (u s)⟫_ℝ)
          (Ici 0) s := by
      intro s hs
      have hu : HasDerivWithinAt u
          (S.generator ⟨u s, by
            rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩)
          (Ici 0) s :=
        S.realOperator_hasDerivWithinAt_Ici x hs
      have hPu : HasDerivWithinAt (fun r ↦ P (u r))
          (P (S.generator ⟨u s, by
            rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩))
          (Ici 0) s :=
        P.hasFDerivAt.comp_hasDerivWithinAt s hu
      simpa only [V] using hu.inner ℝ hPu
    have hg_deriv : ∀ s : ℝ, 0 ≤ s →
        HasDerivWithinAt g
          (Real.exp ((γ / β) * s) * ((γ / β) * V s +
            (⟪u s, P (S.generator ⟨u s, by
                rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩)⟫_ℝ +
              ⟪S.generator ⟨u s, by
                rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩, P (u s)⟫_ℝ)))
          (Ici 0) s := by
      intro s hs
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp ((γ / β) * r))
          (Real.exp ((γ / β) * s) * (γ / β)) (Ici 0) s := by
        have hlin : HasDerivWithinAt (fun r : ℝ ↦ (γ / β) * r) (γ / β) (Ici 0) s := by
          simpa using ((hasDerivAt_id s).const_mul (γ / β)).hasDerivWithinAt (s := Ici 0)
        simpa [mul_comm, Function.comp_def] using
          (Real.hasDerivAt_exp ((γ / β) * s)).comp_hasDerivWithinAt s hlin
      convert hexp.mul (hV_deriv s hs) using 1
      ring
    have hg_anti : AntitoneOn g (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · intro s hs
        exact (hg_deriv s hs).continuousWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        exact ((hg_deriv s hs.le).hasDerivAt
          (Ici_mem_nhds hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        have hgd : HasDerivAt g
            (Real.exp ((γ / β) * s) * ((γ / β) * V s +
              (⟪u s, P (S.generator ⟨u s, by
                  rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩)⟫_ℝ +
                ⟪S.generator ⟨u s, by
                  rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩,
                  P (u s)⟫_ℝ))) s :=
          (hg_deriv s hs.le).hasDerivAt (Ici_mem_nhds hs)
        rw [hgd.deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have hV_ub : V s ≤ β * ‖u s‖ ^ 2 := (hbounds (u s)).2
        have hV_db := hderiv ⟨u s, S.realOperator_mem_domain x.property⟩
        have h1 : (γ / β) * V s ≤ γ * ‖u s‖ ^ 2 := by
          calc (γ / β) * V s ≤ (γ / β) * (β * ‖u s‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hV_ub (div_nonneg hγ.le hβ.le)
            _ = γ * ‖u s‖ ^ 2 := by field_simp [hβ.ne']
        linarith
    have hg_le : g t ≤ g 0 := hg_anti (by simp) ht ht
    have hV_t : α * ‖u t‖ ^ 2 ≤ V t := (hbounds (u t)).1
    have hV_0 : V 0 ≤ β * ‖(x : X)‖ ^ 2 := by
      simpa [V, u, S.realOperator_zero_apply] using (hbounds (x : X)).2
    have hexp_pos : 0 < Real.exp ((γ / β) * t) := Real.exp_pos _
    have hsq : α * ‖u t‖ ^ 2 ≤ β * Real.exp (-((γ / β) * t)) * ‖(x : X)‖ ^ 2 := by
      have hmul : Real.exp ((γ / β) * t) * (α * ‖u t‖ ^ 2) ≤ β * ‖(x : X)‖ ^ 2 := by
        calc Real.exp ((γ / β) * t) * (α * ‖u t‖ ^ 2)
            ≤ Real.exp ((γ / β) * t) * V t := mul_le_mul_of_nonneg_left hV_t hexp_pos.le
          _ = g t := rfl
          _ ≤ g 0 := hg_le
          _ = V 0 := by simp [g]
          _ ≤ β * ‖(x : X)‖ ^ 2 := hV_0
      calc α * ‖u t‖ ^ 2
          = Real.exp (-((γ / β) * t)) * (Real.exp ((γ / β) * t) * (α * ‖u t‖ ^ 2)) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-((γ / β) * t)) * (β * ‖(x : X)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = β * Real.exp (-((γ / β) * t)) * ‖(x : X)‖ ^ 2 := by ring
    have hsq' : ‖u t‖ ^ 2 ≤ (M * Real.exp (ω * t) * ‖(x : X)‖) ^ 2 := by
      have hdiv : ‖u t‖ ^ 2 ≤ (β / α) * Real.exp (-((γ / β) * t)) * ‖(x : X)‖ ^ 2 := by
        refine (mul_le_mul_iff_of_pos_left hα).mp ?_
        calc α * ‖u t‖ ^ 2 ≤ β * Real.exp (-((γ / β) * t)) * ‖(x : X)‖ ^ 2 := hsq
          _ = α * ((β / α) * Real.exp (-((γ / β) * t)) * ‖(x : X)‖ ^ 2) := by
              field_simp [hα.ne']
      have hexp_sq : Real.exp (ω * t) ^ 2 = Real.exp (-((γ / β) * t)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [ω]
        ring
      have hM_sq : β / α ≤ M ^ 2 := by
        calc β / α = Real.sqrt (β / α) ^ 2 := (Real.sq_sqrt (div_nonneg hβ.le hα.le)).symm
          _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_sqrt 2
      calc ‖u t‖ ^ 2
          ≤ (β / α) * Real.exp (-((γ / β) * t)) * ‖(x : X)‖ ^ 2 := hdiv
        _ ≤ M ^ 2 * Real.exp (-((γ / β) * t)) * ‖(x : X)‖ ^ 2 := by gcongr
        _ = (M * Real.exp (ω * t) * ‖(x : X)‖) ^ 2 := by
            rw [← hexp_sq]
            ring
    have hrhs_nonneg : 0 ≤ M * Real.exp (ω * t) * ‖(x : X)‖ := by positivity
    nlinarith [norm_nonneg (u t)]
  refine S.hasGrowthBound_of_bound hM1 fun t ht ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hcont_lhs : Continuous fun y : X ↦ ‖S.realOperator t y‖ :=
    continuous_norm.comp (S.realOperator t).continuous
  have hcont_rhs : Continuous fun y : X ↦ M * Real.exp (ω * t) * ‖y‖ :=
    continuous_const.mul continuous_norm
  have hclosed : IsClosed {y : X | ‖S.realOperator t y‖ ≤ M * Real.exp (ω * t) * ‖y‖} :=
    isClosed_le hcont_lhs hcont_rhs
  have hsub : (S.domain : Set X) ⊆
      {y : X | ‖S.realOperator t y‖ ≤ M * Real.exp (ω * t) * ‖y‖} :=
    fun y hy ↦ hdom_bound ⟨y, hy⟩ t ht
  have hcl : closure (S.domain : Set X) ⊆
      {y : X | ‖S.realOperator t y‖ ≤ M * Real.exp (ω * t) * ‖y‖} :=
    hclosed.closure_subset_iff.mpr hsub
  rw [S.dense_domain.closure_eq] at hcl
  exact hcl (by simp)

/-- Theorem 1 (Eq. (13)): if `S` is a strongly continuous semigroup on a
real Hilbert space `X` admitting a bounded quadratic Lyapunov functional `x ↦ ⟪x, P x⟫_ℝ` with
`α ‖x‖² ≤ ⟪x, P x⟫ ≤ β ‖x‖²` and `⟪x, P (A x)⟫ + ⟪A x, P x⟫ ≤ -γ ‖x‖²` on `S.domain` for
`α, β, γ > 0`, then `S` is uniformly exponentially stable. -/
theorem isUniformlyExponentiallyStable_of_lyapunov {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X) (P : X →L[ℝ] X)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hbounds : ∀ x : X, α * ‖x‖ ^ 2 ≤ ⟪x, P x⟫_ℝ ∧ ⟪x, P x⟫_ℝ ≤ β * ‖x‖ ^ 2)
    (hderiv : ∀ x : S.domain,
      ⟪(x : X), P (S.generator ⟨(x : X), by rw [S.generator_domain]; exact x.property⟩)⟫_ℝ +
        ⟪S.generator ⟨(x : X), by rw [S.generator_domain]; exact x.property⟩, P (x : X)⟫_ℝ ≤
          -γ * ‖(x : X)‖ ^ 2) :
    S.IsUniformlyExponentiallyStable := by
  refine S.isUniformlyExponentiallyStable_iff.mpr
    ⟨γ / (2 * β), by positivity, max 1 (Real.sqrt (β / α)), ?_⟩
  simpa only [neg_div] using hasGrowthBound_of_lyapunov S P hα hβ hγ hbounds hderiv

end

end Papers.arxiv_1812_07186
