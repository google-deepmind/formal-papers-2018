module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Azhar Hussain, Muhammad Ishfaq, Tanzeela Kanwal, Stojan Radenović, "Gerghaty type results via
simulation and \mathcal{C}-class functions with application", arXiv:1810.10868 (v1),
https://arxiv.org/abs/1810.10868. Original paper copyright (c) 2018 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1810_10868.DirichletGreen
public import Papers.arxiv_1810_10868.MetricFixedPoint

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Application to Second-Order Two-Point Dirichlet Boundary Value Problems

Section 5 ("Application to Differential Equations", lines 609–709) of Hussain, Ishfaq, Kanwal, and
Radenović, *Gerghaty type results via simulation and $\mathcal{C}$-class functions with
application* (`arXiv:1810.10868v1`), building on `DirichletGreen` and `MetricFixedPoint`:

1. Resonant Sturm–Liouville counterexamples at eigenvalue $\pi^2$
   (`add_endpoints_eq_zero_of_neg_deriv_deriv_eq_pi_sq_mul`,
   `not_exists_contDiffOn_bvp_one_one_sin_resonance`,
   `not_exists_contDiffOn_bvp_zero_zero_sin_resonance`) and vacuous $\xi \equiv 0$ satisfaction of
   the strict/non-strict clauses (`xiZeroMismatch_satisfies_literal_assumptions`).
2. Pointwise Ćirić forcing dominance (`HasGreenPointwiseContraction`,
   `hasGreenPointwiseContraction_of_pointwise`), uniform $[0, 1]$ $\xi$-admissibility
   (`HasUniformXiAdmissibility`, `hasUniformXiAdmissibility_of_pointwise`), sequential
   $\xi$-regularity (`HasUniformXiSubseqRegularity`, `hasUniformXiSubseqRegularity_of_pointwise`),
   `uniformXiAlpha`, the $1/8$-Ćirić estimate
   `dist_unitGreenOperator_le_one_eighth_mul_ciricThreeDist`, and
   `isZAlphaGGeraghtyContractionWith_unitGreenOperator`.
3. Counterexample (`nonTransitiveStepXi`, `not_isTriangularAlphaAdmissible_of_bvp_assumptions`)
   showing `(i)`–`(iv)` do not imply triangular $\alpha$-admissibility; $C^2([0, 1])$ Dirichlet
   existence and uniform Picard convergence under transitive $0 \le \xi$
   (`exists_contDiffOn_dirichletBVP_of_transitive_xi`), unconditionally without transitivity via
   `HasUniformXiSubseqRegularity` (`exists_contDiffOn_dirichletBVP_of_xi_regular`), operator
   continuity (`exists_contDiffOn_dirichletBVP_of_xi_admissible`), or direct pointwise `(i)`–`(iii)`
   (`exists_contDiffOn_dirichletBVP_of_pointwise`), and for $u(0) = u(1) = 1$ via affine shift
   (`exists_contDiffOn_inhomogeneous_one_one_dirichletBVP`).
4. A concrete nonlinear witness (`clampedHalfPlusTimeForcing`, `orderDiffXi`) yielding a
   non-identically-zero $C^2([0, 1])$ solution
   (`exists_nondegenerate_contDiffOn_clampedHalfPlusTimeBVP`).

## Main declarations

- `add_endpoints_eq_zero_of_neg_deriv_deriv_eq_pi_sq_mul`,
  `not_exists_contDiffOn_bvp_one_one_sin_resonance`,
  `not_exists_contDiffOn_bvp_zero_zero_sin_resonance`,
  `xiZeroMismatch_satisfies_literal_assumptions`.
- `HasGreenPointwiseContraction`, `hasGreenPointwiseContraction_of_pointwise`,
  `HasUniformXiAdmissibility`, `hasUniformXiAdmissibility_of_pointwise`,
  `HasUniformXiSubseqRegularity`, `hasUniformXiSubseqRegularity_of_pointwise`, `uniformXiAlpha`,
  `one_le_uniformXiAlpha_iff`, `isAlphaAdmissible_uniformXiAlpha_iff`,
  `isTriangularAlphaAdmissible_uniformXiAlpha`, `isGeraghtyFunction_const`,
  `dist_unitGreenOperator_le_one_eighth_mul_ciricThreeDist`,
  `isZAlphaGGeraghtyContractionWith_unitGreenOperator`,
  `isZAlphaGGeraghtyContraction_unitGreenOperator`.
- `nonTransitiveStepXi`, `not_isTriangularAlphaAdmissible_of_bvp_assumptions`,
  `exists_contDiffOn_dirichletBVP_of_transitive_xi`, `dist_iterate_unitGreenOperator_succ_le`,
  `cauchySeq_iterate_unitGreenOperator`, `exists_contDiffOn_dirichletBVP_of_xi_regular`,
  `exists_contDiffOn_dirichletBVP_of_xi_admissible`,
  `exists_contDiffOn_dirichletBVP_of_pointwise`, `continuousOn_uncurry_shiftOne`,
  `exists_contDiffOn_inhomogeneous_one_one_dirichletBVP`.
- `clampedHalfPlusTimeForcing`, `orderDiffXi`, `orderDiffXi_nonneg_trans`,
  `continuousOn_uncurry_clampedHalfPlusTimeForcing`,
  `hasGreenPointwiseContraction_clampedHalfPlusTimeForcing`,
  `hasUniformXiAdmissibility_clampedHalfPlusTimeForcing`,
  `hasUniformXiSubseqRegularity_orderDiffXi`, `orderDiffXi_zero_unitGreenOperator_nonneg`,
  `exists_nondegenerate_contDiffOn_clampedHalfPlusTimeBVP`.

## Source correspondence

- Source file: `main.tex` (`arXiv:1810.10868v1`, Section 5, lines 609–709)
- Equations `(21)`–`(23)` and `(i)`–`(iv)` (lines 619–657): `HasGreenPointwiseContraction`,
  `hasGreenPointwiseContraction_of_pointwise`, `HasUniformXiAdmissibility`,
  `hasUniformXiAdmissibility_of_pointwise`, `HasUniformXiSubseqRegularity`,
  `hasUniformXiSubseqRegularity_of_pointwise`, `not_exists_contDiffOn_bvp_one_one_sin_resonance`,
  `not_exists_contDiffOn_bvp_zero_zero_sin_resonance`,
  `xiZeroMismatch_satisfies_literal_assumptions`
- Equation `(24)` (lines 658–674): `dist_unitGreenOperator_le_one_eighth_mul_ciricThreeDist`
- Equation `(25)` and $\alpha$-admissibility (lines 675–703): `isGeraghtyFunction_const`,
  `uniformXiAlpha`, `one_le_uniformXiAlpha_iff`, `isAlphaAdmissible_uniformXiAlpha_iff`,
  `isTriangularAlphaAdmissible_uniformXiAlpha`,
  `isZAlphaGGeraghtyContractionWith_unitGreenOperator`,
  `isZAlphaGGeraghtyContraction_unitGreenOperator`
- Theorem 5.1 (lines 644–647, 705–708):
  `nonTransitiveStepXi`, `not_isTriangularAlphaAdmissible_of_bvp_assumptions`,
  `exists_contDiffOn_dirichletBVP_of_transitive_xi`,
  `exists_contDiffOn_dirichletBVP_of_xi_regular`,
  `exists_contDiffOn_dirichletBVP_of_xi_admissible`,
  `exists_contDiffOn_dirichletBVP_of_pointwise`,
  `exists_contDiffOn_inhomogeneous_one_one_dirichletBVP`,
  `exists_nondegenerate_contDiffOn_clampedHalfPlusTimeBVP`

## Formalization notes

In `arXiv:1810.10868v1`, Section 5 contains two statement discrepancies documented and resolved
below:

1. **Boundary values in Equation `(21)` (line 622), Green integral Equations `(22)`–`(23)`
   (lines 652, 656), and strict vs non-strict $\xi$ inequalities (`(i)`–`(iv)`, lines 635–640, 658,
   681)**: Line 622 prints $x(0) = x(1) = 1$, whereas $G(t, s)$ vanishes at $t = 0, 1$, so
   $x(t) = \int_0^1 G(t, s) f(s, x(s))\,ds$ (Equation `(22)`) enforces $x(0) = x(1) = 0$
   (`unitGreenOperator_zero`, `unitGreenOperator_one`), while $u = 1 + v$ solves $u(0) = u(1) = 1$
   for $(t, v) \mapsto f(t, 1 + v)$ (`exists_contDiffOn_inhomogeneous_one_one_dirichletBVP`).
   Moreover, `(i)`, `(iii)`, `(iv)` and $\alpha$ (line 681) write $\xi > 0$ whereas `(ii)` and line
   658 write $\xi \ge 0$: for $\xi \equiv 0$ and any continuous $f$, literal `(i)`–`(iv)` hold
   vacuously (`xiZeroMismatch_satisfies_literal_assumptions`), yet neither $-u'' = \pi^2 u$ with
   $u(0) = u(1) = 1$ (`not_exists_contDiffOn_bvp_one_one_sin_resonance`) nor $-u'' = \pi^2 u + 1$
   with $u(0) = u(1) = 0$ (`not_exists_contDiffOn_bvp_zero_zero_sin_resonance`) admits a
   $C^2([0, 1])$ solution. Consistent non-strict $0 \le \xi(\cdot, \cdot)$ resolves this.
2. **Function evaluation in `(i)` (lines 635 vs 664), uniform $[0, 1]$ quantification in `(iii)`
   (lines 639 vs 699–701), and Picard convergence without transitivity of $\xi$ (line 705)**: Line
   635 writes $|a - Ta|$ and $|b - Tb|$ for $T$ on $C([0, 1])$, whereas line 664 evaluates
   $|x(s) - Tx(s)|$ and $|y(s) - Ty(s)|$ (`HasGreenPointwiseContraction`,
   `hasGreenPointwiseContraction_of_pointwise`), and lines 699–701 apply `(iii)` uniformly across
   $t \in [0, 1]$ (`HasUniformXiAdmissibility`, implied by pointwise `(iii)` via
   `hasUniformXiAdmissibility_of_pointwise`). Line 705 cites Theorem 3.1, which assumes triangular
   $\alpha$-admissibility (transitivity of $0 \le \xi$,
   `exists_contDiffOn_dirichletBVP_of_transitive_xi`), whereas `(i)`–`(iv)` do not imply
   triangular $\alpha$-admissibility (`nonTransitiveStepXi`,
   `not_isTriangularAlphaAdmissible_of_bvp_assumptions`); because Equation `(24)` gives factor
   $1/8 < 1$, Picard iterates contract by $1/8$ without transitivity, yielding $C^2([0, 1])$
   solutions via `HasUniformXiSubseqRegularity` (`exists_contDiffOn_dirichletBVP_of_xi_regular`),
   continuity of `unitGreenOperator` (`exists_contDiffOn_dirichletBVP_of_xi_admissible`), and
   directly from pointwise `(i)`–`(iii)` (`exists_contDiffOn_dirichletBVP_of_pointwise`).
-/

@[expose] public section

namespace Papers.arxiv_1810_10868

open Filter Function Metric Set Topology

/-! ### 1. Resonant Sturm–Liouville Counterexamples and Strict/Non-Strict $\xi$ Mismatch -/

section ResonanceCounterexamples

private lemma contDiffOn_two_Icc_hasDerivAt {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt u (derivWithin u (Set.Icc 0 1) t) t ∧
      HasDerivAt (derivWithin u (Set.Icc 0 1)) (deriv (deriv u) t) t := by
  have hu_d :=
    ((hu.differentiableOn (by decide)).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hdu_d := ((((hu.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
    (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have heq : derivWithin u (Set.Icc 0 1) =ᶠ[𝓝 t] deriv u :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  rw [heq.self_of_nhds]; exact ⟨hu_d, hdu_d.congr_of_eventuallyEq heq⟩

/-- Fredholm boundary constraint at the first Dirichlet eigenvalue $\pi^2$: every $C^2([0, 1])$
solution of $-u''(t) = \pi^2 u(t)$ on $(0, 1)$ satisfies $u(0) + u(1) = 0$. -/
theorem add_endpoints_eq_zero_of_neg_deriv_deriv_eq_pi_sq_mul {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1))
    (hode : ∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = Real.pi ^ 2 * u t) : u 0 + u 1 = 0 := by
  let du : ℝ → ℝ := derivWithin u (Set.Icc 0 1)
  have hdu_cont : ContinuousOn du (Set.Icc 0 1) :=
    (hu.derivWithin (uniqueDiffOn_Icc zero_lt_one) (m := 1) (by norm_num)).continuousOn
  let w : ℝ → ℝ := fun t ↦ du t * Real.sin (Real.pi * t) - Real.pi * u t * Real.cos (Real.pi * t)
  have hw_cont : ContinuousOn w (Set.Icc 0 1) :=
    (hdu_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).sub
      ((continuousOn_const.mul hu.continuousOn).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
  have hw_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w 0 t := fun t ht ↦ by
    obtain ⟨hu_d, hdu_d⟩ := contDiffOn_two_Icc_hasDerivAt hu ht
    have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have hu'' : deriv (deriv u) t = -(Real.pi ^ 2 * u t) := by linarith [hode t ht]
    convert (hdu_d.fun_mul ((Real.hasDerivAt_sin (Real.pi * t)).comp t hlin)).fun_sub
      ((hu_d.const_mul Real.pi).fun_mul ((Real.hasDerivAt_cos (Real.pi * t)).comp t hlin)) using 1
    · rfl
    · dsimp only [Function.comp_def]; rw [hu'']; ring
  have hmid : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hw_const : ∀ t ∈ Set.Icc 0 1, w t = w (1 / 2) := fun t ht ↦
    ((closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).symm.trans_subset
      (c := Set.Icc 0 1 ∩ w ⁻¹' {w (1 / 2)})
      (closure_minimal (fun s hs ↦ ⟨Ioo_subset_Icc_self hs,
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun x hx ↦ (hw_deriv x hx).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ (hw_deriv x hx).deriv) hs hmid⟩)
        (hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)) ht).2
  have hw_eq := (hw_const 1 ⟨zero_le_one, le_rfl⟩).trans (hw_const 0 ⟨le_rfl, zero_le_one⟩).symm
  simp only [w, mul_zero, mul_one, Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi] at hw_eq
  exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)

/-- Nonexistence of a $C^2([0, 1])$ solution to $-u''(t) = \pi^2 u(t)$ on $(0, 1)$ with
$u(0) = 1$ and $u(1) = 1$. -/
theorem not_exists_contDiffOn_bvp_one_one_sin_resonance :
    ¬ ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧ u 0 = 1 ∧ u 1 = 1 ∧
      ∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = Real.pi ^ 2 * u t := by
  rintro ⟨u, hu, hu0, hu1, hode⟩
  linarith [add_endpoints_eq_zero_of_neg_deriv_deriv_eq_pi_sq_mul hu hode]

/-- Nonexistence of a $C^2([0, 1])$ solution to $-u''(t) = \pi^2 u(t) + 1$ on $(0, 1)$ with
$u(0) = 0$ and $u(1) = 0$. -/
theorem not_exists_contDiffOn_bvp_zero_zero_sin_resonance :
    ¬ ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
      ∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = Real.pi ^ 2 * u t + 1 := by
  rintro ⟨u, hu, hu0, hu1, hode⟩
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  let c : ℝ := 1 / Real.pi ^ 2
  let u₁ : ℝ → ℝ := fun t ↦ u t + c
  have hu₁ : ContDiffOn ℝ 2 u₁ (Set.Icc 0 1) := hu.add contDiffOn_const
  have hode₁ : ∀ t ∈ Set.Ioo 0 1, -deriv (deriv u₁) t = Real.pi ^ 2 * u₁ t := fun t ht ↦ by
    have hdu : deriv u₁ =ᶠ[𝓝 t] deriv u := eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
      obtain ⟨hu_s, -⟩ := contDiffOn_two_Icc_hasDerivAt hu hs
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] at hu_s
      exact (hu_s.add_const c).deriv
    rw [hdu.deriv_eq, hode t ht]; dsimp [u₁, c]; field_simp [hpi2]
  have hsum := add_endpoints_eq_zero_of_neg_deriv_deriv_eq_pi_sq_mul hu₁ hode₁
  have hc_pos : 0 < c := by positivity
  dsimp [u₁] at hsum; linarith

/-- For $\xi \equiv 0$ and any continuous forcing $f : [0, 1] \times \mathbb{R} \to \mathbb{R}$,
literal conditions with strict $\xi > 0$ in the contraction, $\xi$-admissibility, and sequential
regularity clauses paired with non-strict $\xi \ge 0$ in the initial-witness clause all hold
vacuously, even on resonant right-hand sides admitting no $C^2([0, 1])$ solution. -/
theorem xiZeroMismatch_satisfies_literal_assumptions (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ)) :
    let ξ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    (∀ (t : Set.Icc (0 : ℝ) 1) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)), ξ (x t) (y t) > 0 →
      |f t.1 (x t) - f t.1 (y t)| ≤
        max (max |x t - y t| |x t - unitGreenOperator f hf x t|)
          |y t - unitGreenOperator f hf y t|) ∧
    (∃ x₀ : C(Set.Icc (0 : ℝ) 1, ℝ),
      ∀ t : Set.Icc (0 : ℝ) 1, ξ (x₀ t) (unitGreenOperator f hf x₀ t) ≥ 0) ∧
    (∀ (t : Set.Icc (0 : ℝ) 1) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)), ξ (x t) (y t) > 0 →
      ξ (unitGreenOperator f hf x t) (unitGreenOperator f hf y t) > 0) ∧
    (∀ (t : Set.Icc (0 : ℝ) 1) (u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (x : C(Set.Icc (0 : ℝ) 1, ℝ)),
      Tendsto u atTop (nhds x) → (∀ n : ℕ, ξ (u n t) (u (n + 1) t) > 0) →
      ∀ n : ℕ, ξ (u n t) (x t) > 0) :=
  ⟨fun _ _ _ h ↦ absurd h (lt_irrefl 0), ⟨0, fun _ ↦ le_rfl⟩,
    fun _ _ _ h ↦ absurd h (lt_irrefl 0), fun _ _ _ _ h ↦ absurd (h 0) (lt_irrefl 0)⟩

end ResonanceCounterexamples

/-! ### 2. Contraction Estimate and $\mathcal{Z}_{(\alpha, \mathcal{G})}$-Geraghty Structure -/

section GreenOperatorContraction

/-- Pointwise Ćirić forcing dominance on $C([0, 1], \mathbb{R})$ whenever $0 \le \xi(x(t), y(t))$
across $t \in [0, 1]$. -/
def HasGreenPointwiseContraction (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ)) (ξ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t)) →
    ∀ t : Set.Icc (0 : ℝ) 1, |f t.1 (x t) - f t.1 (y t)| ≤
      max (max |x t - y t| |x t - unitGreenOperator f hf x t|) |y t - unitGreenOperator f hf y t|

/-- Uniform $[0, 1]$ $\xi$-admissibility of `unitGreenOperator f hf`. -/
def HasUniformXiAdmissibility (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ)) (ξ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t)) →
    ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (unitGreenOperator f hf x t) (unitGreenOperator f hf y t)

/-- Uniform sequential $\xi$-regularity on $C([0, 1], \mathbb{R})$ for convergent sequences with
nonnegative consecutive $\xi$-steps across $[0, 1]$. -/
def HasUniformXiSubseqRegularity (ξ : ℝ → ℝ → ℝ) : Prop :=
  ∀ (u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (x : C(Set.Icc (0 : ℝ) 1, ℝ)),
    Tendsto u atTop (nhds x) → (∀ n : ℕ, ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (u n t) (u (n + 1) t)) →
    ∀ n : ℕ, ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (u n t) (x t)

/-- Uniform $\xi$-indicator weight on $C([0, 1], \mathbb{R})$, equal to $1$ when
$0 \le \xi(x(t), y(t))$ for all $t \in [0, 1]$ and $0$ otherwise. -/
noncomputable def uniformXiAlpha (ξ : ℝ → ℝ → ℝ) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ := by
  classical exact if ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t) then 1 else 0

lemma uniformXiAlpha_def (ξ : ℝ → ℝ → ℝ) :
    uniformXiAlpha ξ = fun x y : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ by
      classical exact if ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t) then 1 else 0 := rfl

@[simp, grind =] lemma uniformXiAlpha_of_forall_nonneg {ξ : ℝ → ℝ → ℝ}
    {x y : C(Set.Icc (0 : ℝ) 1, ℝ)} (h : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t)) :
    uniformXiAlpha ξ x y = 1 := by rw [uniformXiAlpha_def]; dsimp only; split_ifs; rfl

@[grind =] lemma uniformXiAlpha_of_not_forall_nonneg {ξ : ℝ → ℝ → ℝ}
    {x y : C(Set.Icc (0 : ℝ) 1, ℝ)} (h : ¬ ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t)) :
    uniformXiAlpha ξ x y = 0 := by rw [uniformXiAlpha_def]; dsimp only; split_ifs; rfl

/-- Characterization of $1 \le \alpha_\xi(x, y)$ as uniform nonnegativity $0 \le \xi(x(t), y(t))$
across $t \in [0, 1]$. -/
@[simp, grind =] theorem one_le_uniformXiAlpha_iff {ξ : ℝ → ℝ → ℝ}
    {x y : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    1 ≤ uniformXiAlpha ξ x y ↔ ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t) := by
  by_cases h : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t)
  · rw [uniformXiAlpha_of_forall_nonneg h]; exact ⟨fun _ ↦ h, fun _ ↦ le_rfl⟩
  · rw [uniformXiAlpha_of_not_forall_nonneg h]
    exact ⟨fun h1 ↦ absurd h1 (by norm_num), fun h' ↦ absurd h' h⟩

lemma hasUniformXiSubseqRegularity_def (ξ : ℝ → ℝ → ℝ) :
    HasUniformXiSubseqRegularity ξ =
      (∀ (u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (x : C(Set.Icc (0 : ℝ) 1, ℝ)), Tendsto u atTop (nhds x) →
        (∀ n : ℕ, ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (u n t) (u (n + 1) t)) →
        ∀ n : ℕ, ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (u n t) (x t)) := rfl

@[grind =] lemma hasUniformXiSubseqRegularity_iff {ξ : ℝ → ℝ → ℝ} :
    HasUniformXiSubseqRegularity ξ ↔
      ∀ (u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (x : C(Set.Icc (0 : ℝ) 1, ℝ)), Tendsto u atTop (nhds x) →
        (∀ n : ℕ, ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (u n t) (u (n + 1) t)) →
        ∀ n : ℕ, ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (u n t) (x t) := Iff.rfl

/-- Coordinatewise sequential $\xi$-regularity implies `HasUniformXiSubseqRegularity`. -/
theorem hasUniformXiSubseqRegularity_of_pointwise {ξ : ℝ → ℝ → ℝ}
    (h : ∀ (t : Set.Icc (0 : ℝ) 1) (u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))
        (x : C(Set.Icc (0 : ℝ) 1, ℝ)),
      Tendsto u atTop (nhds x) → (∀ n : ℕ, 0 ≤ ξ (u n t) (u (n + 1) t)) →
      ∀ n : ℕ, 0 ≤ ξ (u n t) (x t)) :
    HasUniformXiSubseqRegularity ξ := fun u x hu hstep n t ↦ h t u x hu (fun k ↦ hstep k t) n

variable {f : ℝ → ℝ → ℝ} {hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ)}
  {ξ : ℝ → ℝ → ℝ}

lemma hasGreenPointwiseContraction_def (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ)) (ξ : ℝ → ℝ → ℝ) :
    HasGreenPointwiseContraction f hf ξ =
      (∀ x y : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t)) →
        ∀ t : Set.Icc (0 : ℝ) 1, |f t.1 (x t) - f t.1 (y t)| ≤
          max (max |x t - y t| |x t - unitGreenOperator f hf x t|)
            |y t - unitGreenOperator f hf y t|) := rfl

@[grind =] lemma hasGreenPointwiseContraction_iff :
    HasGreenPointwiseContraction f hf ξ ↔
      ∀ x y : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t)) →
        ∀ t : Set.Icc (0 : ℝ) 1, |f t.1 (x t) - f t.1 (y t)| ≤
          max (max |x t - y t| |x t - unitGreenOperator f hf x t|)
            |y t - unitGreenOperator f hf y t| := Iff.rfl

lemma hasUniformXiAdmissibility_def (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ)) (ξ : ℝ → ℝ → ℝ) :
    HasUniformXiAdmissibility f hf ξ =
      (∀ x y : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t)) →
        ∀ t : Set.Icc (0 : ℝ) 1,
          0 ≤ ξ (unitGreenOperator f hf x t) (unitGreenOperator f hf y t)) := rfl

@[grind =] lemma hasUniformXiAdmissibility_iff :
    HasUniformXiAdmissibility f hf ξ ↔
      ∀ x y : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t)) →
        ∀ t : Set.Icc (0 : ℝ) 1,
          0 ≤ ξ (unitGreenOperator f hf x t) (unitGreenOperator f hf y t) := Iff.rfl

/-- Pointwise Ćirić forcing bound at each $t \in [0, 1]$ implies `HasGreenPointwiseContraction`. -/
theorem hasGreenPointwiseContraction_of_pointwise
    (h : ∀ (t : Set.Icc (0 : ℝ) 1) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)), 0 ≤ ξ (x t) (y t) →
      |f t.1 (x t) - f t.1 (y t)| ≤
        max (max |x t - y t| |x t - unitGreenOperator f hf x t|)
          |y t - unitGreenOperator f hf y t|) :
    HasGreenPointwiseContraction f hf ξ := fun x y hxy t ↦ h t x y (hxy t)

/-- Pointwise $\xi$-preservation at each $t \in [0, 1]$ implies `HasUniformXiAdmissibility`. -/
theorem hasUniformXiAdmissibility_of_pointwise
    (h : ∀ (t : Set.Icc (0 : ℝ) 1) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)),
      0 ≤ ξ (x t) (y t) → 0 ≤ ξ (unitGreenOperator f hf x t) (unitGreenOperator f hf y t)) :
    HasUniformXiAdmissibility f hf ξ := fun x y hxy t ↦ h t x y (hxy t)

/-- Equivalence between `IsAlphaAdmissible (uniformXiAlpha ξ) (unitGreenOperator f hf)` and
`HasUniformXiAdmissibility f hf ξ`. -/
theorem isAlphaAdmissible_uniformXiAlpha_iff :
    IsAlphaAdmissible (uniformXiAlpha ξ) (unitGreenOperator f hf) ↔
      HasUniformXiAdmissibility f hf ξ := by
  simp only [isAlphaAdmissible_iff, hasUniformXiAdmissibility_iff, one_le_uniformXiAlpha_iff]

/-- Under nonnegative-transitivity of $\xi$, `HasUniformXiAdmissibility` upgrades to
`IsTriangularAlphaAdmissible (uniformXiAlpha ξ) (unitGreenOperator f hf)`. -/
theorem isTriangularAlphaAdmissible_uniformXiAlpha
    (htrans : ∀ a b c : ℝ, 0 ≤ ξ a b → 0 ≤ ξ b c → 0 ≤ ξ a c)
    (hadm : HasUniformXiAdmissibility f hf ξ) :
    IsTriangularAlphaAdmissible (uniformXiAlpha ξ) (unitGreenOperator f hf) := by
  rw [isTriangularAlphaAdmissible_iff]
  refine ⟨isAlphaAdmissible_uniformXiAlpha_iff.mpr hadm, fun x z y hxz hzy ↦ ?_⟩
  rw [one_le_uniformXiAlpha_iff] at hxz hzy ⊢
  exact fun t ↦ htrans (x t) (z t) (y t) (hxz t) (hzy t)

/-- Every constant map $t \mapsto q$ with $0 \le q < 1$ belongs to `IsGeraghtyFunction`. -/
theorem isGeraghtyFunction_const {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IsGeraghtyFunction (fun _ ↦ q) :=
  isGeraghtyFunction_iff.mpr ⟨fun _ _ ↦ ⟨hq0, hq1⟩,
    fun _ _ htend ↦ absurd (tendsto_nhds_unique tendsto_const_nhds htend) hq1.ne⟩

/-- Uniform $1/8$-Ćirić contraction bound on $C([0, 1], \mathbb{R})$ under
`HasGreenPointwiseContraction f hf ξ` whenever $0 \le \xi(x(t), y(t))$ across $[0, 1]$. -/
theorem dist_unitGreenOperator_le_one_eighth_mul_ciricThreeDist
    (hcontr : HasGreenPointwiseContraction f hf ξ) {x y : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hxy : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t)) :
    dist (unitGreenOperator f hf x) (unitGreenOperator f hf y) ≤
      (1 / 8) * ciricThreeDist (unitGreenOperator f hf) x y := by
  refine dist_unitGreenOperator_le hf fun t ↦ (hcontr x y hxy t).trans ?_
  rw [ciricThreeDist_apply]
  exact max_le_max (max_le_max (abs_sub_apply_le_dist x y t)
    (abs_sub_apply_le_dist x (unitGreenOperator f hf x) t))
    (abs_sub_apply_le_dist y (unitGreenOperator f hf y) t)

/-- Under `HasGreenPointwiseContraction f hf ξ`, `unitGreenOperator f hf` is a
$\mathcal{Z}_{(\alpha, \mathcal{G})}$-Geraghty contraction at threshold $0$ for
$\zeta(t, s) = \frac{1}{4}s - t$, $\alpha = \mathrm{uniformXiAlpha}\,\xi$, and $\beta \equiv 1/2$.
-/
theorem isZAlphaGGeraghtyContractionWith_unitGreenOperator
    (hcontr : HasGreenPointwiseContraction f hf ξ) :
    IsZAlphaGGeraghtyContractionWith 0 (fun t s ↦ 1 / 4 * s - t) (uniformXiAlpha ξ)
      (fun _ ↦ 1 / 2) (unitGreenOperator f hf) := by
  rw [isZAlphaGGeraghtyContractionWith_iff]
  refine ⟨isGeraghtyFunction_const (by norm_num) (by norm_num), fun x y ↦ ?_⟩
  by_cases hxy : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x t) (y t)
  · rw [uniformXiAlpha_of_forall_nonneg hxy, one_mul]
    linarith [dist_unitGreenOperator_le_one_eighth_mul_ciricThreeDist hcontr hxy]
  · rw [uniformXiAlpha_of_not_forall_nonneg hxy, zero_mul]
    linarith [ciricThreeDist_nonneg (unitGreenOperator f hf) x y]

/-- Existential `IsZAlphaGGeraghtyContraction` corollary for `unitGreenOperator f hf`. -/
theorem isZAlphaGGeraghtyContraction_unitGreenOperator
    (hcontr : HasGreenPointwiseContraction f hf ξ) :
    IsZAlphaGGeraghtyContraction 0 (fun t s ↦ 1 / 4 * s - t) (uniformXiAlpha ξ)
      (unitGreenOperator f hf) :=
  (isZAlphaGGeraghtyContractionWith_unitGreenOperator hcontr).isZAlphaGGeraghtyContraction

end GreenOperatorContraction

/-! ### 3. $C^2([0, 1])$ Dirichlet Boundary Value Problem Existence Theorems -/

section DirichletBVPExistence

/-- Non-transitive step comparison function equal to $0$ on $(0, 0)$, $(0, 1)$, and $(1, 2)$,
and $-1$ elsewhere. -/
noncomputable def nonTransitiveStepXi (a b : ℝ) : ℝ :=
  if (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then 0 else -1

lemma nonTransitiveStepXi_def :
    nonTransitiveStepXi = fun a b : ℝ ↦
      if (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then 0 else -1 := rfl

lemma nonTransitiveStepXi_apply (a b : ℝ) :
    nonTransitiveStepXi a b =
      if (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then 0 else -1 := rfl

@[simp, grind =] lemma nonTransitiveStepXi_nonneg_iff {a b : ℝ} :
    0 ≤ nonTransitiveStepXi a b ↔ (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by
  rw [nonTransitiveStepXi_apply]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ le_rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by norm_num), fun h' ↦ absurd h' h⟩

/-- For zero forcing $f \equiv 0$ and `nonTransitiveStepXi`, pointwise Ćirić forcing dominance,
the initial witness $0 \le \xi(x_0(t), (Tx_0)(t))$ at $x_0 = 0$, pointwise $\xi$-preservation, and
pointwise sequential $\xi$-regularity all hold, yet `unitGreenOperator` is not triangular
$\alpha$-admissible with respect to `uniformXiAlpha nonTransitiveStepXi`. -/
theorem not_isTriangularAlphaAdmissible_of_bvp_assumptions :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ) := continuousOn_const
    (∀ (t : Set.Icc (0 : ℝ) 1) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)),
      0 ≤ nonTransitiveStepXi (x t) (y t) →
      |f t.1 (x t) - f t.1 (y t)| ≤
        max (max |x t - y t| |x t - unitGreenOperator f hf x t|)
          |y t - unitGreenOperator f hf y t|) ∧
    (∀ t : Set.Icc (0 : ℝ) 1,
      0 ≤ nonTransitiveStepXi ((0 : C(Set.Icc (0 : ℝ) 1, ℝ)) t)
        (unitGreenOperator f hf 0 t)) ∧
    (∀ (t : Set.Icc (0 : ℝ) 1) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)),
      0 ≤ nonTransitiveStepXi (x t) (y t) →
      0 ≤ nonTransitiveStepXi (unitGreenOperator f hf x t) (unitGreenOperator f hf y t)) ∧
    (∀ (t : Set.Icc (0 : ℝ) 1) (u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))
        (x : C(Set.Icc (0 : ℝ) 1, ℝ)),
      Tendsto u atTop (nhds x) →
      (∀ n : ℕ, 0 ≤ nonTransitiveStepXi (u n t) (u (n + 1) t)) →
      ∀ n : ℕ, 0 ≤ nonTransitiveStepXi (u n t) (x t)) ∧
    ¬ IsTriangularAlphaAdmissible (uniformXiAlpha nonTransitiveStepXi)
      (unitGreenOperator (fun _ _ ↦ 0) continuousOn_const) := by
  intro f hf
  have hT0 : ∀ (x : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1),
      unitGreenOperator f hf x t = 0 := fun x t ↦ by simp [unitGreenOperator_apply, f]
  refine ⟨fun t x y _ ↦ ?_, fun t ↦ by simp [hT0], fun t x y _ ↦ by simp [hT0],
    fun t u x hu hstep n ↦ ?_, fun htri ↦ ?_⟩
  · simp only [f, sub_self, abs_zero]
    exact le_max_of_le_left (le_max_of_le_left (abs_nonneg _))
  · have hu0 : ∀ k : ℕ, u k t = 0 := fun k ↦ by
      rcases nonTransitiveStepXi_nonneg_iff.mp (hstep k) with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h2⟩
      · exact h0
      · exact h0
      · exfalso
        rcases nonTransitiveStepXi_nonneg_iff.mp (hstep (k + 1)) with
          ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith
    have heval : Tendsto (fun k ↦ u k t) atTop (nhds (x t)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ by simpa only [Real.dist_eq] using abs_sub_apply_le_dist (u k) x t)
        (tendsto_iff_dist_tendsto_zero.mp hu))
    have hx0 : x t = 0 := tendsto_nhds_unique heval
      (tendsto_const_nhds.congr fun k ↦ (hu0 k).symm)
    simp [hu0 n, hx0]
  · have h2 := (isTriangularAlphaAdmissible_iff.mp htri).2
      (ContinuousMap.const _ 0) (ContinuousMap.const _ 1) (ContinuousMap.const _ 2)
      (one_le_uniformXiAlpha_iff.mpr fun _ ↦ by simp)
      (one_le_uniformXiAlpha_iff.mpr fun _ ↦ by simp)
    have h02 := (one_le_uniformXiAlpha_iff.mp h2) ⟨0, left_mem_Icc.mpr zero_le_one⟩
    simp only [ContinuousMap.const_apply, nonTransitiveStepXi_nonneg_iff] at h02
    norm_num at h02

variable {f : ℝ → ℝ → ℝ} {hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ)}
  {ξ : ℝ → ℝ → ℝ}

/-- Existence of a $C^2([0, 1])$ homogeneous Dirichlet solution and uniform Picard convergence
via the abstract $\mathcal{Z}_{(\alpha, \mathcal{G})}$-Geraghty fixed-point theorem when
$0 \le \xi(\cdot, \cdot)$ is transitive on $\mathbb{R}$. -/
theorem exists_contDiffOn_dirichletBVP_of_transitive_xi
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    (htrans : ∀ a b c : ℝ, 0 ≤ ξ a b → 0 ≤ ξ b c → 0 ≤ ξ a c)
    (hcontr : HasGreenPointwiseContraction f hf ξ) (hadm : HasUniformXiAdmissibility f hf ξ)
    {x₀ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx₀ : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x₀ t) (unitGreenOperator f hf x₀ t)) :
    ∃ (x : C(Set.Icc (0 : ℝ) 1, ℝ)) (u : ℝ → ℝ), IsFixedPt (unitGreenOperator f hf) x ∧
      Tendsto (fun n ↦ (unitGreenOperator f hf)^[n] x₀) atTop (nhds x) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, u t.1 = x t) ∧ ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
      u 0 = 0 ∧ u 1 = 0 ∧ (∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = f t (u t)) ∧
      (∀ t ∈ Set.Icc 0 1, -iteratedDerivWithin 2 u (Set.Icc 0 1) t = f t (u t)) := by
  have hζ := isCGSimulationFunction_linearSub (q := (1 / 4 : ℝ)) (by norm_num)
  have hZ := isZAlphaGGeraghtyContractionWith_unitGreenOperator hcontr
  obtain ⟨x, hfp, htend⟩ := hZ.exists_fixedPt_and_tendsto_of_continuous hζ
    (Or.inl fun _ _ ↦ by norm_num) (continuous_unitGreenOperator hf)
    (isTriangularAlphaAdmissible_uniformXiAlpha htrans hadm) (one_le_uniformXiAlpha_iff.mpr hx₀)
  obtain ⟨u, hux, hu2, hu0, hu1, hode, hit⟩ :=
    exists_contDiffOn_two_of_isFixedPt_unitGreenOperator hf hfp
  exact ⟨x, u, hfp, htend, hux, hu2, hu0, hu1, hode, hit⟩

private lemma xi_iterate_succ_nonneg (hadm : HasUniformXiAdmissibility f hf ξ)
    {x₀ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx₀ : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x₀ t) (unitGreenOperator f hf x₀ t)) (n : ℕ) :
    ∀ t : Set.Icc (0 : ℝ) 1,
      0 ≤ ξ ((unitGreenOperator f hf)^[n] x₀ t) ((unitGreenOperator f hf)^[n + 1] x₀ t) :=
  one_le_uniformXiAlpha_iff.mp ((isAlphaAdmissible_uniformXiAlpha_iff.mpr hadm).one_le_iterate_succ
    (one_le_uniformXiAlpha_iff.mpr hx₀) n)

/-- Geometric $1/8$ contraction of consecutive Picard iterates of `unitGreenOperator f hf` from an
admissible initial function $x_0$, requiring no transitivity assumption on $\xi$. -/
theorem dist_iterate_unitGreenOperator_succ_le (hcontr : HasGreenPointwiseContraction f hf ξ)
    (hadm : HasUniformXiAdmissibility f hf ξ) {x₀ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx₀ : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x₀ t) (unitGreenOperator f hf x₀ t)) (n : ℕ) :
    dist ((unitGreenOperator f hf)^[n + 1] x₀) ((unitGreenOperator f hf)^[n + 2] x₀) ≤
      (1 / 8) * dist ((unitGreenOperator f hf)^[n] x₀) ((unitGreenOperator f hf)^[n + 1] x₀) := by
  have hstep := dist_unitGreenOperator_le_one_eighth_mul_ciricThreeDist hcontr
    (xi_iterate_succ_nonneg hadm hx₀ n)
  set T := unitGreenOperator f hf
  simp only [ciricThreeDist_apply, iterate_succ_apply', max_self] at hstep ⊢
  rcases le_total (dist (T (T^[n] x₀)) (T (T (T^[n] x₀)))) (dist (T^[n] x₀) (T (T^[n] x₀)))
    with hle | hge
  · rwa [max_eq_left hle] at hstep
  · rw [max_eq_right hge] at hstep
    linarith [dist_nonneg (x := T^[n] x₀) (y := T (T^[n] x₀)),
      dist_nonneg (x := T (T^[n] x₀)) (y := T (T (T^[n] x₀)))]

/-- Every Picard orbit of `unitGreenOperator f hf` from $x_0$ with $0 \le \xi(x_0(t), (Tx_0)(t))$
on $[0, 1]$ is Cauchy in $C([0, 1], \mathbb{R})$ without assuming transitivity of $\xi$. -/
theorem cauchySeq_iterate_unitGreenOperator (hcontr : HasGreenPointwiseContraction f hf ξ)
    (hadm : HasUniformXiAdmissibility f hf ξ) {x₀ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx₀ : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x₀ t) (unitGreenOperator f hf x₀ t)) :
    CauchySeq (fun n ↦ (unitGreenOperator f hf)^[n] x₀) := by
  refine cauchySeq_of_le_geometric (1 / 8) (dist x₀ (unitGreenOperator f hf x₀)) (by norm_num)
    fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    calc dist ((unitGreenOperator f hf)^[n + 1] x₀) ((unitGreenOperator f hf)^[n + 2] x₀)
        ≤ (1 / 8) * dist ((unitGreenOperator f hf)^[n] x₀) ((unitGreenOperator f hf)^[n + 1] x₀) :=
          dist_iterate_unitGreenOperator_succ_le hcontr hadm hx₀ n
      _ ≤ (1 / 8) * (dist x₀ (unitGreenOperator f hf x₀) * (1 / 8) ^ n) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = dist x₀ (unitGreenOperator f hf x₀) * (1 / 8) ^ (n + 1) := by ring

/-- Unconditional $C^2([0, 1])$ homogeneous Dirichlet BVP existence and uniform Picard convergence
via `HasUniformXiSubseqRegularity`, without transitivity of $\xi$ or operator continuity. -/
theorem exists_contDiffOn_dirichletBVP_of_xi_regular
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    (hcontr : HasGreenPointwiseContraction f hf ξ) (hadm : HasUniformXiAdmissibility f hf ξ)
    (hreg : HasUniformXiSubseqRegularity ξ) {x₀ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx₀ : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x₀ t) (unitGreenOperator f hf x₀ t)) :
    ∃ (x : C(Set.Icc (0 : ℝ) 1, ℝ)) (u : ℝ → ℝ), IsFixedPt (unitGreenOperator f hf) x ∧
      Tendsto (fun n ↦ (unitGreenOperator f hf)^[n] x₀) atTop (nhds x) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, u t.1 = x t) ∧ ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
      u 0 = 0 ∧ u 1 = 0 ∧ (∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = f t (u t)) ∧
      (∀ t ∈ Set.Icc 0 1, -iteratedDerivWithin 2 u (Set.Icc 0 1) t = f t (u t)) := by
  let T := unitGreenOperator f hf
  let orb : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦ T^[n] x₀
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_iterate_unitGreenOperator hcontr hadm hx₀)
  have hlim_xi := hreg orb x hx (xi_iterate_succ_nonneg hadm hx₀)
  have hx_succ : Tendsto (fun n ↦ orb (n + 1)) atTop (nhds x) :=
    (tendsto_add_atTop_iff_nat 1).mpr hx
  have hbound : ∀ n : ℕ, dist (orb (n + 1)) (T x) ≤ (1 / 8) * ciricThreeDist T (orb n) x :=
    fun n ↦ by simpa only [orb, T, iterate_succ_apply'] using
      dist_unitGreenOperator_le_one_eighth_mul_ciricThreeDist hcontr (hlim_xi n)
  have hRHS : Tendsto (fun n ↦ (1 / 8 : ℝ) * ciricThreeDist T (orb n) x) atTop
      (nhds ((1 / 8 : ℝ) * dist x (T x))) := by
    have hd1 : Tendsto (fun n ↦ dist (orb n) x) atTop (nhds 0) := by
      simpa using hx.dist (tendsto_const_nhds (x := x))
    have hd2 : Tendsto (fun n ↦ dist (orb n) (orb (n + 1))) atTop (nhds 0) := by
      simpa using hx.dist hx_succ
    have hmax := (hd1.max hd2).max (tendsto_const_nhds (x := dist x (T x)))
    rw [show max (max 0 0) (dist x (T x)) = dist x (T x) by simp [dist_nonneg]] at hmax
    exact (hmax.congr fun n ↦ by
      simp only [ciricThreeDist_apply, orb, T, iterate_succ_apply']).const_mul (1 / 8 : ℝ)
  have hd_le := le_of_tendsto_of_tendsto (hx_succ.dist tendsto_const_nhds) hRHS
    (Eventually.of_forall hbound)
  have hfp : IsFixedPt T x := by
    rw [IsFixedPt, ← dist_eq_zero, dist_comm]; linarith [dist_nonneg (x := x) (y := T x)]
  obtain ⟨u, hux, hu2, hu0, hu1, hode, hit⟩ :=
    exists_contDiffOn_two_of_isFixedPt_unitGreenOperator hf hfp
  exact ⟨x, u, hfp, hx, hux, hu2, hu0, hu1, hode, hit⟩

/-- Unconditional $C^2([0, 1])$ homogeneous Dirichlet BVP existence and uniform Picard convergence
without transitivity of $\xi$ or sequential $\xi$-regularity, via continuity of
`unitGreenOperator f hf`. -/
theorem exists_contDiffOn_dirichletBVP_of_xi_admissible
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    (hcontr : HasGreenPointwiseContraction f hf ξ) (hadm : HasUniformXiAdmissibility f hf ξ)
    {x₀ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx₀ : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x₀ t) (unitGreenOperator f hf x₀ t)) :
    ∃ (x : C(Set.Icc (0 : ℝ) 1, ℝ)) (u : ℝ → ℝ), IsFixedPt (unitGreenOperator f hf) x ∧
      Tendsto (fun n ↦ (unitGreenOperator f hf)^[n] x₀) atTop (nhds x) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, u t.1 = x t) ∧ ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
      u 0 = 0 ∧ u 1 = 0 ∧ (∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = f t (u t)) ∧
      (∀ t ∈ Set.Icc 0 1, -iteratedDerivWithin 2 u (Set.Icc 0 1) t = f t (u t)) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_iterate_unitGreenOperator hcontr hadm hx₀)
  have hc : Tendsto (fun n ↦ unitGreenOperator f hf ((unitGreenOperator f hf)^[n] x₀)) atTop
      (nhds (unitGreenOperator f hf x)) := ((continuous_unitGreenOperator hf).tendsto x).comp hx
  have hc' : Tendsto (fun n ↦ (unitGreenOperator f hf)^[n + 1] x₀) atTop
      (nhds (unitGreenOperator f hf x)) := by simpa only [iterate_succ_apply'] using hc
  have hfp := tendsto_nhds_unique hc' ((tendsto_add_atTop_iff_nat 1).mpr hx)
  obtain ⟨u, hux, hu2, hu0, hu1, hode, hit⟩ :=
    exists_contDiffOn_two_of_isFixedPt_unitGreenOperator hf hfp
  exact ⟨x, u, hfp, hx, hux, hu2, hu0, hu1, hode, hit⟩

/-- Direct pointwise $C^2([0, 1])$ homogeneous Dirichlet BVP existence and uniform Picard
convergence from pointwise Ćirić forcing dominance, pointwise $\xi$-preservation, and an initial
function $x_0$ with $0 \le \xi(x_0(t), (Tx_0)(t))$ across $t \in [0, 1]$. -/
theorem exists_contDiffOn_dirichletBVP_of_pointwise
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    (hcontr : ∀ (t : Set.Icc (0 : ℝ) 1) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)), 0 ≤ ξ (x t) (y t) →
      |f t.1 (x t) - f t.1 (y t)| ≤
        max (max |x t - y t| |x t - unitGreenOperator f hf x t|)
          |y t - unitGreenOperator f hf y t|)
    (hadm : ∀ (t : Set.Icc (0 : ℝ) 1) (x y : C(Set.Icc (0 : ℝ) 1, ℝ)),
      0 ≤ ξ (x t) (y t) → 0 ≤ ξ (unitGreenOperator f hf x t) (unitGreenOperator f hf y t))
    {x₀ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx₀ : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x₀ t) (unitGreenOperator f hf x₀ t)) :
    ∃ (x : C(Set.Icc (0 : ℝ) 1, ℝ)) (u : ℝ → ℝ), IsFixedPt (unitGreenOperator f hf) x ∧
      Tendsto (fun n ↦ (unitGreenOperator f hf)^[n] x₀) atTop (nhds x) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, u t.1 = x t) ∧ ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
      u 0 = 0 ∧ u 1 = 0 ∧ (∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = f t (u t)) ∧
      (∀ t ∈ Set.Icc 0 1, -iteratedDerivWithin 2 u (Set.Icc 0 1) t = f t (u t)) :=
  exists_contDiffOn_dirichletBVP_of_xi_admissible hf
    (hasGreenPointwiseContraction_of_pointwise hcontr)
    (hasUniformXiAdmissibility_of_pointwise hadm) hx₀

/-- Joint continuity on $[0, 1] \times \mathbb{R}$ of the shifted forcing
$(t, v) \mapsto f(t, 1 + v)$. -/
theorem continuousOn_uncurry_shiftOne
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ)) :
    ContinuousOn (Function.uncurry fun t v ↦ f t (1 + v)) (Set.Icc 0 1 ×ˢ Set.univ) :=
  hf.comp (continuousOn_fst.prodMk (continuousOn_const.add continuousOn_snd))
    fun _ hp ↦ ⟨hp.1, trivial⟩

/-- Inhomogeneous two-point Dirichlet BVP existence for $u(0) = u(1) = 1$ via the affine shift
$u(t) = 1 + v(t)$ associated with $g(t, v) = f(t, 1 + v)$. -/
theorem exists_contDiffOn_inhomogeneous_one_one_dirichletBVP
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    (hcontr : HasGreenPointwiseContraction (fun t v ↦ f t (1 + v))
      (continuousOn_uncurry_shiftOne hf) ξ)
    (hadm : HasUniformXiAdmissibility (fun t v ↦ f t (1 + v))
      (continuousOn_uncurry_shiftOne hf) ξ) {x₀ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx₀ : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ ξ (x₀ t)
      (unitGreenOperator (fun t v ↦ f t (1 + v)) (continuousOn_uncurry_shiftOne hf) x₀ t)) :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧ u 0 = 1 ∧ u 1 = 1 ∧
      (∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = f t (u t)) ∧
      (∀ t ∈ Set.Icc 0 1, -iteratedDerivWithin 2 u (Set.Icc 0 1) t = f t (u t)) ∧
      (∀ t ∈ Set.Icc 0 1,
        u t = 1 + ∫ s in (0 : ℝ)..1, unitDirichletGreen t s * f s (u s)) := by
  let hg := continuousOn_uncurry_shiftOne hf
  obtain ⟨vMap, v, hfp, -, hv_eq, hv2, hv0, hv1, hv_ode, hv_it⟩ :=
    exists_contDiffOn_dirichletBVP_of_xi_admissible hg hcontr hadm hx₀
  let u : ℝ → ℝ := fun t ↦ 1 + v t
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hdu_within : EqOn (derivWithin u (Set.Icc 0 1)) (derivWithin v (Set.Icc 0 1))
      (Set.Icc 0 1) := fun t ht ↦ by
    have hv_dw := ((hv2.differentiableOn (by decide)) t ht).hasDerivWithinAt
    simpa only [zero_add] using
      ((hasDerivWithinAt_const t (Set.Icc 0 1) (1 : ℝ)).fun_add hv_dw).derivWithin (hud t ht)
  refine ⟨u, contDiffOn_const.add hv2, by simp [u, hv0], by simp [u, hv1],
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hdu : deriv u =ᶠ[𝓝 t] deriv v := eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
      obtain ⟨hv_s, -⟩ := contDiffOn_two_Icc_hasDerivAt hv2 hs
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] at hv_s
      simpa only [zero_add] using ((hasDerivAt_const s (1 : ℝ)).fun_add hv_s).deriv
    rw [hdu.deriv_eq, hv_ode t ht]
  · have hit_v := hv_it t ht
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one] at hit_v ⊢
    rwa [derivWithin_congr hdu_within (hdu_within ht)]
  · have hvt : v t = unitGreenOperator (fun t v ↦ f t (1 + v)) hg vMap ⟨t, ht⟩ := by
      rw [hv_eq ⟨t, ht⟩, hfp.eq]
    rw [unitGreenOperator_apply] at hvt
    have hint_eq : EqOn
        (fun s ↦ unitDirichletGreen t s * f s (1 + vMap (Set.projIcc 0 1 zero_le_one s)))
        (fun s ↦ unitDirichletGreen t s * f s (u s)) (uIcc 0 1) := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      dsimp only [u]; rw [Set.projIcc_of_mem zero_le_one hs, ← hv_eq ⟨s, hs⟩]
    dsimp only [u]; rw [hvt, intervalIntegral.integral_congr hint_eq]

end DirichletBVPExistence

/-! ### 4. Concrete Non-Degenerate Nonlinear Intended-Domain Witness -/

section ConcreteNonlinearWitness

/-- Concrete bounded-slope nonlinear forcing $f(t, u) = \frac{1}{2} \max(-1, \min(1, u)) + t$. -/
noncomputable def clampedHalfPlusTimeForcing (t u : ℝ) : ℝ := 1 / 2 * max (-1) (min 1 u) + t

lemma clampedHalfPlusTimeForcing_def :
    clampedHalfPlusTimeForcing = fun t u : ℝ ↦ 1 / 2 * max (-1) (min 1 u) + t := rfl

@[simp, grind =] lemma clampedHalfPlusTimeForcing_apply (t u : ℝ) :
    clampedHalfPlusTimeForcing t u = 1 / 2 * max (-1) (min 1 u) + t := rfl

/-- Order-difference comparison function $\xi(a, b) = b - a$, encoding $a \le b$ as
$0 \le \xi(a, b)$. -/
def orderDiffXi (a b : ℝ) : ℝ := b - a

lemma orderDiffXi_def : orderDiffXi = fun a b : ℝ ↦ b - a := rfl

@[simp, grind =] lemma orderDiffXi_apply (a b : ℝ) : orderDiffXi a b = b - a := rfl

/-- Nonnegative-transitivity of `orderDiffXi` on $\mathbb{R}$. -/
theorem orderDiffXi_nonneg_trans (a b c : ℝ) (hab : 0 ≤ orderDiffXi a b)
    (hbc : 0 ≤ orderDiffXi b c) : 0 ≤ orderDiffXi a c := by
  simp only [orderDiffXi_apply] at hab hbc ⊢; linarith

/-- Joint continuity of `clampedHalfPlusTimeForcing` on $[0, 1] \times \mathbb{R}$. -/
theorem continuousOn_uncurry_clampedHalfPlusTimeForcing :
    ContinuousOn (Function.uncurry clampedHalfPlusTimeForcing) (Set.Icc 0 1 ×ˢ Set.univ) :=
  ((continuous_const.mul
    (continuous_const.max (continuous_const.min continuous_snd))).add continuous_fst).continuousOn

private lemma clampedHalfPlusTimeForcing_mono (t : ℝ) {a b : ℝ} (hab : a ≤ b) :
    clampedHalfPlusTimeForcing t a ≤ clampedHalfPlusTimeForcing t b := by
  simp only [clampedHalfPlusTimeForcing_apply]
  linarith [max_le_max_left (-1) (min_le_min_left 1 hab)]

private lemma abs_sub_clampedHalfPlusTimeForcing_le (t a b : ℝ) :
    |clampedHalfPlusTimeForcing t a - clampedHalfPlusTimeForcing t b| ≤ |a - b| := by
  have hclamp : ∀ {u v : ℝ}, u ≤ v → max (-1) (min 1 v) - max (-1) (min 1 u) ≤ v - u :=
    fun {u v} huv ↦ by
      have hmin : min 1 v - min 1 u ≤ v - u := by
        rcases le_total 1 u with hu1 | hu1
        · rw [min_eq_left hu1, min_eq_left (hu1.trans huv)]; linarith
        · rw [min_eq_right hu1]; linarith [min_le_right 1 v]
      linarith [max_le (by linarith [le_max_left (-1 : ℝ) (min 1 u)] :
          (-1 : ℝ) ≤ max (-1) (min 1 u) + (v - u))
        (by linarith [le_max_right (-1 : ℝ) (min 1 u)] :
          min 1 v ≤ max (-1) (min 1 u) + (v - u))]
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (clampedHalfPlusTimeForcing_mono t hab)),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    simp only [clampedHalfPlusTimeForcing_apply]
    linarith [hclamp hab, max_le_max_left (-1) (min_le_min_left 1 hab)]
  · rw [abs_of_nonneg (sub_nonneg.mpr (clampedHalfPlusTimeForcing_mono t hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    simp only [clampedHalfPlusTimeForcing_apply]
    linarith [hclamp hba, max_le_max_left (-1) (min_le_min_left 1 hba)]

/-- `clampedHalfPlusTimeForcing` satisfies `HasGreenPointwiseContraction` for `orderDiffXi`. -/
theorem hasGreenPointwiseContraction_clampedHalfPlusTimeForcing :
    HasGreenPointwiseContraction clampedHalfPlusTimeForcing
      continuousOn_uncurry_clampedHalfPlusTimeForcing orderDiffXi :=
  fun x y _ t ↦ (abs_sub_clampedHalfPlusTimeForcing_le t.1 (x t) (y t)).trans
    ((le_max_left _ _).trans (le_max_left _ _))

/-- `clampedHalfPlusTimeForcing` satisfies `HasUniformXiAdmissibility` for `orderDiffXi`. -/
theorem hasUniformXiAdmissibility_clampedHalfPlusTimeForcing :
    HasUniformXiAdmissibility clampedHalfPlusTimeForcing
      continuousOn_uncurry_clampedHalfPlusTimeForcing orderDiffXi := by
  let hf := continuousOn_uncurry_clampedHalfPlusTimeForcing
  intro x y hxy t
  rw [orderDiffXi_apply, sub_nonneg, unitGreenOperator_apply, unitGreenOperator_apply]
  have hG : ContinuousOn (unitDirichletGreen t.1) (Set.Icc 0 1) :=
    (continuous_uncurry_unitDirichletGreen.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hG.mul (continuousOn_unitGreenRhs hf x)).intervalIntegrable_of_Icc zero_le_one)
    ((hG.mul (continuousOn_unitGreenRhs hf y)).intervalIntegrable_of_Icc zero_le_one) fun s hs ↦ ?_
  have hs_ord : x (Set.projIcc 0 1 zero_le_one s) ≤ y (Set.projIcc 0 1 zero_le_one s) := by
    have h := hxy (Set.projIcc 0 1 zero_le_one s); rwa [orderDiffXi_apply, sub_nonneg] at h
  exact mul_le_mul_of_nonneg_left (clampedHalfPlusTimeForcing_mono s hs_ord)
    (unitDirichletGreen_nonneg t.2 hs)

/-- `orderDiffXi` satisfies `HasUniformXiSubseqRegularity` on $C([0, 1], \mathbb{R})$. -/
theorem hasUniformXiSubseqRegularity_orderDiffXi : HasUniformXiSubseqRegularity orderDiffXi := by
  intro u x hu hstep n t
  have hmono : Monotone (fun k ↦ u k t) := monotone_nat_of_le_succ fun k ↦ by
    have hk := hstep k t; rwa [orderDiffXi_apply, sub_nonneg] at hk
  have heval : Tendsto (fun k ↦ u k t) atTop (nhds (x t)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ by simpa only [Real.dist_eq] using abs_sub_apply_le_dist (u k) x t)
      (tendsto_iff_dist_tendsto_zero.mp hu))
  rw [orderDiffXi_apply, sub_nonneg]; exact hmono.ge_of_tendsto heval n

/-- Initial-witness inequality $0 \le \mathrm{orderDiffXi}(0(t), (T 0)(t))$ across $t \in [0, 1]$
for `clampedHalfPlusTimeForcing`. -/
theorem orderDiffXi_zero_unitGreenOperator_nonneg (t : Set.Icc (0 : ℝ) 1) :
    0 ≤ orderDiffXi ((0 : C(Set.Icc (0 : ℝ) 1, ℝ)) t) (unitGreenOperator clampedHalfPlusTimeForcing
      continuousOn_uncurry_clampedHalfPlusTimeForcing 0 t) := by
  rw [orderDiffXi_apply, ContinuousMap.coe_zero, Pi.zero_apply, sub_zero, unitGreenOperator_apply]
  refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ mul_nonneg
    (unitDirichletGreen_nonneg t.2 hs) ?_
  simp only [clampedHalfPlusTimeForcing_apply, ContinuousMap.coe_zero, Pi.zero_apply]
  rw [min_eq_right zero_le_one, max_eq_right (by norm_num)]; linarith [hs.1]

/-- Complete non-degenerate nonlinear intended-domain instantiation: `clampedHalfPlusTimeForcing`
and `orderDiffXi` satisfy all hypotheses of the homogeneous Dirichlet BVP existence theorems and
admit a non-identically-zero $C^2([0, 1])$ solution $u$ with uniform Picard convergence from $0$. -/
theorem exists_nondegenerate_contDiffOn_clampedHalfPlusTimeBVP :
    ∃ (x : C(Set.Icc (0 : ℝ) 1, ℝ)) (u : ℝ → ℝ),
      IsFixedPt (unitGreenOperator clampedHalfPlusTimeForcing
        continuousOn_uncurry_clampedHalfPlusTimeForcing) x ∧
      Tendsto (fun n ↦ (unitGreenOperator clampedHalfPlusTimeForcing
        continuousOn_uncurry_clampedHalfPlusTimeForcing)^[n] 0) atTop (nhds x) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, u t.1 = x t) ∧ ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
      u 0 = 0 ∧ u 1 = 0 ∧
      (∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = clampedHalfPlusTimeForcing t (u t)) ∧
      (∀ t ∈ Set.Icc 0 1,
        -iteratedDerivWithin 2 u (Set.Icc 0 1) t = clampedHalfPlusTimeForcing t (u t)) ∧
      (∃ t ∈ Set.Icc (0 : ℝ) 1, u t ≠ 0) := by
  obtain ⟨x, u, hfp, htend, hux, hu2, hu0, hu1, hode, hit⟩ :=
    exists_contDiffOn_dirichletBVP_of_xi_regular continuousOn_uncurry_clampedHalfPlusTimeForcing
      hasGreenPointwiseContraction_clampedHalfPlusTimeForcing
      hasUniformXiAdmissibility_clampedHalfPlusTimeForcing
      hasUniformXiSubseqRegularity_orderDiffXi orderDiffXi_zero_unitGreenOperator_nonneg
  refine ⟨x, u, hfp, htend, hux, hu2, hu0, hu1, hode, hit, ?_⟩
  by_contra hzero; push Not at hzero
  have hmid_oo : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hdu_ev : deriv u =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmid_oo] with s hs
    have hs_ev : u =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun r hr ↦ hzero r hr
    rw [hs_ev.deriv_eq, deriv_const]
  have hd2 : deriv (deriv u) (1 / 2) = 0 := by rw [hdu_ev.deriv_eq, deriv_const]
  have hode_mid := hode (1 / 2) hmid_oo
  rw [hd2, hzero (1 / 2) (Ioo_subset_Icc_self hmid_oo), clampedHalfPlusTimeForcing_apply,
    min_eq_right zero_le_one, max_eq_right (by norm_num)] at hode_mid
  norm_num at hode_mid

end ConcreteNonlinearWitness

end Papers.arxiv_1810_10868
