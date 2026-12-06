module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Wei Shi, Cesar A. Uribe,
   Angelia Nedich, Anna Scaglione, "Accelerating Incremental Gradient Optimization with
   Curvature Information", arXiv:1806.00125v2, https://arxiv.org/abs/1806.00125. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_00125.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Perturbed Gradient and Accelerated Estimation-Sequence Analysis for CIAG and A-CIAG

Perturbation bounds viewing Curvature-Aided Incremental Aggregated Gradient (`CIAG`) and
Accelerated `CIAG` (`A-CIAG`) as inexact full-gradient and inexact Nesterov accelerated-gradient
methods on arbitrary real Hilbert spaces `H`.

All iteration indices are 0-based (`k : ℕ` corresponds to `k + 1` in the 1-based indexing of the
source paper, so index `0` corresponds to initial step `1`).

## Main declarations

* Component Hessian Taylor bound: `norm_gradient_sub_taylor_le`.
* Perturbed full-gradient contraction and `CIAG` step bound:
  `norm_perturbedGradStep_sub_sq_le`,
  `ciagIterGap_succ_le_of_isMinOn`,
  `ciagIterGap_succ_le`.
* Nesterov estimation sequence for `A-CIAG`:
  `aciagEstFunc`, `aciagEstFunc_def`,
  `aciagEstFunc_zero`, `aciagEstFunc_succ`,
  `aciagEstVertex`, `aciagEstVertex_def`,
  `aciagEstVertex_zero`, `aciagEstVertex_succ`,
  `aciagEstMin`, `aciagEstMin_def`,
  `aciagEstMin_zero`.
* Canonical quadratic form and vertex-extrapolation identity:
  `aciagEstFunc_eq_min_add_quad`,
  `aciagEstMin_le_aciagEstFunc`,
  `isMinOn_aciagEstVertex`,
  `aciagEstVertex_sub_extrap`.
* Estimation-sequence upper and lower bounds and `A-CIAG` perturbed optimality-gap bound:
  `aciagEstFunc_sub_le`,
  `aciagEstMin_sub_le_of_isMinOn`,
  `aciagEstMin_sub_le`,
  `aciagEstMin_succ_eq`,
  `aciagIter_sub_aciagEstMin_succ_le`,
  `aciagIter_sub_aciagEstMin_le_sum`,
  `aciagFuncGap_succ_le_sharp_of_isMinOn`,
  `aciagFuncGap_succ_le_sharp`,
  `aciagFuncGap_succ_le_of_isMinOn`,
  `aciagFuncGap_succ_le`.

## Source correspondence

Read against `ciag_journal_Final.tex` (`arXiv:1806.00125v2`), using 0-based iteration indices
`k : ℕ` for the paper's 1-based `k + 1`:

* Lemma 1: `norm_gradient_sub_taylor_le`.
* Proposition 1, Eq. (40):
  `norm_perturbedGradStep_sub_sq_le`,
  `ciagIterGap_succ_le_of_isMinOn`,
  `ciagIterGap_succ_le`.
* Appendix D (Eqs. (72)–(73), Eqs. (75)–(77), Eqs. (80)–(82)) and Subsection D.1:
  `aciagEstFunc`, `aciagEstVertex`, `aciagEstMin`,
  `aciagEstFunc_eq_min_add_quad`, `aciagEstVertex_sub_extrap`,
  `aciagEstFunc_sub_le`, `aciagEstMin_sub_le_of_isMinOn`,
  `aciagEstMin_sub_le`, `aciagEstMin_succ_eq`,
  `aciagIter_sub_aciagEstMin_succ_le`,
  `aciagIter_sub_aciagEstMin_le_sum`.
* Proposition 2, Eq. (41):
  `aciagFuncGap_succ_le_sharp_of_isMinOn`,
  `aciagFuncGap_succ_le_sharp`,
  `aciagFuncGap_succ_le_of_isMinOn`,
  `aciagFuncGap_succ_le`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_1806_00125

/-! ### Private scalar recursion and square-root helpers -/

private lemma linear_rec_succ_le {ρ : ℝ} (hρ : 0 ≤ ρ) {Δ B : ℕ → ℝ}
    (hstep : ∀ k : ℕ, Δ (k + 1) ≤ ρ * Δ k + B k) (k : ℕ) :
    Δ (k + 1) ≤ ρ ^ (k + 1) * Δ 0 + ∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k - ℓ) * B ℓ := by
  induction k with
  | zero =>
    simpa using hstep 0
  | succ k ih =>
    have hmul : ρ * Δ (k + 1) ≤
        ρ * (ρ ^ (k + 1) * Δ 0 + ∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k - ℓ) * B ℓ) :=
      mul_le_mul_of_nonneg_left ih hρ
    have hsum : ρ * ∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k - ℓ) * B ℓ =
        ∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k + 1 - ℓ) * B ℓ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓk : ℓ ≤ k := (Finset.mem_Icc.1 hℓ).2
      rw [Nat.succ_sub hℓk, pow_succ', mul_assoc]
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (k + 1)), Nat.sub_self, pow_zero, one_mul]
    calc Δ (k + 2)
        ≤ ρ * Δ (k + 1) + B (k + 1) := hstep (k + 1)
      _ ≤ ρ * (ρ ^ (k + 1) * Δ 0 + ∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k - ℓ) * B ℓ) + B (k + 1) := by
          linarith
      _ = ρ ^ (k + 2) * Δ 0 +
            ((∑ ℓ ∈ Finset.Icc 0 k, ρ ^ (k + 1 - ℓ) * B ℓ) + B (k + 1)) := by
          rw [mul_add, hsum, ← mul_assoc, ← pow_succ']
          ring

private lemma sqrt_div_eq_sqrt_mul_div {μ γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 ≤ γ) :
    Real.sqrt (γ / μ) = Real.sqrt (μ * γ) / μ := by
  have hlhs : 0 ≤ Real.sqrt (γ / μ) := Real.sqrt_nonneg _
  have hrhs : 0 ≤ Real.sqrt (μ * γ) / μ := div_nonneg (Real.sqrt_nonneg _) hμ.le
  refine (sq_eq_sq₀ hlhs hrhs).1 ?_
  rw [Real.sq_sqrt (div_nonneg hγ0 hμ.le), div_pow, Real.sq_sqrt (mul_nonneg hμ.le hγ0)]
  field_simp [hμ.ne']

private lemma mul_sqrt_div_eq {μ γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 ≤ γ) :
    Real.sqrt (μ * γ) * Real.sqrt (γ / μ) = γ := by
  rw [sqrt_div_eq_sqrt_mul_div hμ hγ0, ← mul_div_assoc, ← sq,
    Real.sq_sqrt (mul_nonneg hμ.le hγ0), mul_div_cancel_left₀ γ hμ.ne']

private lemma one_sub_sqrt_le_nonneg {x : ℝ} (hx : x ≤ 1) : 0 ≤ 1 - Real.sqrt x := by
  have hs : Real.sqrt x ≤ 1 := by
    by_cases hx0 : x ≤ 0
    · rw [Real.sqrt_eq_zero_of_nonpos hx0]
      exact zero_le_one
    · rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hx
  linarith

/-! ### 1. Quadratic Hessian Taylor error bound -/

section HessianTaylor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Quadratic first-order Taylor approximation bound for the gradient of a function `f_i` whose
Hessian operator is `L_Hi`-Lipschitz continuous. -/
theorem norm_gradient_sub_taylor_le {L_Hi : ℝ} {f_i : H → ℝ}
    (h : TauCeti.HasLipschitzHessian L_Hi f_i) (θ θ' : H) :
    ‖gradient f_i θ - (gradient f_i θ' + TauCeti.hessianOperator f_i θ' (θ - θ'))‖ ≤
      (L_Hi / 2) * ‖θ - θ'‖ ^ 2 := by
  rw [← sub_sub]
  exact h.norm_gradient_sub_sub_hessian_le θ' θ

end HessianTaylor

/-! ### 2. Perturbed full-gradient contraction and CIAG step bound -/

section PerturbedGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single-step squared-distance bound for an inexact gradient-descent step `θ - γ • (g θ + e)`
on a `μ`-strongly convex (`0 < μ`), `L`-smooth (`0 < L`) objective `F` with step size
`0 ≤ γ ≤ 2 / (μ + L)` relative to a global minimizer `θStar`. -/
theorem norm_perturbedGradStep_sub_sq_le {μ L γ : ℝ} {F : H → ℝ} {g : H → H} {θStar : H}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hmin : IsMinOn F univ θStar)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / (μ + L)) (θ e : H) :
    ‖(θ - γ • (g θ + e)) - θStar‖ ^ 2 ≤
      (1 - 2 * γ * (μ * L / (μ + L))) * ‖θ - θStar‖ ^ 2 +
        γ ^ 2 * ‖e‖ ^ 2 + 2 * γ * ‖θ - θStar‖ * ‖e‖ := by
  set u : H := θ - θStar
  have hg0 : g θStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hcoer : μ * L / (μ + L) * ‖u‖ ^ 2 + 1 / (μ + L) * ‖g θ‖ ^ 2 ≤ ⟪g θ, u⟫_ℝ := by
    simpa only [u, hg0, sub_zero] using
      TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hμ hL hconv hsmooth θ θStar
  have hexp_fg : ‖u - γ • g θ‖ ^ 2 = ‖u‖ ^ 2 - 2 * γ * ⟪g θ, u⟫_ℝ + γ ^ 2 * ‖g θ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u (g θ), norm_smul,
      Real.norm_of_nonneg hγ0, mul_pow]
    ring
  have hcoer_mul : 2 * γ * (μ * L / (μ + L) * ‖u‖ ^ 2 + 1 / (μ + L) * ‖g θ‖ ^ 2) ≤
      2 * γ * ⟪g θ, u⟫_ℝ :=
    mul_le_mul_of_nonneg_left hcoer (by positivity)
  have hgrad_term : γ * (γ - 2 / (μ + L)) * ‖g θ‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hγ0 (sub_nonpos.2 hγ)) (sq_nonneg _)
  have hfg_sq : ‖u - γ • g θ‖ ^ 2 ≤ (1 - 2 * γ * (μ * L / (μ + L))) * ‖u‖ ^ 2 := by
    have hid : ‖u‖ ^ 2 - 2 * γ * (μ * L / (μ + L) * ‖u‖ ^ 2 + 1 / (μ + L) * ‖g θ‖ ^ 2) +
          γ ^ 2 * ‖g θ‖ ^ 2 =
        (1 - 2 * γ * (μ * L / (μ + L))) * ‖u‖ ^ 2 + γ * (γ - 2 / (μ + L)) * ‖g θ‖ ^ 2 := by
      ring
    linarith
  have hrate_le_one : 1 - 2 * γ * (μ * L / (μ + L)) ≤ 1 := by
    have hnn : 0 ≤ 2 * γ * (μ * L / (μ + L)) := by positivity
    linarith
  have hfg_le_u : ‖u - γ • g θ‖ ≤ ‖u‖ := by
    have hsq_u : ‖u - γ • g θ‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      hfg_sq.trans (by nlinarith [sq_nonneg ‖u‖])
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq_u
  have hsplit : (θ - γ • (g θ + e)) - θStar = (u - γ • g θ) - γ • e := by
    dsimp only [u]
    rw [smul_add]
    abel
  have hexp_err : ‖(u - γ • g θ) - γ • e‖ ^ 2 =
      ‖u - γ • g θ‖ ^ 2 - 2 * γ * ⟪u - γ • g θ, e⟫_ℝ + γ ^ 2 * ‖e‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ0, mul_pow]
    ring
  have hcs : -⟪u - γ • g θ, e⟫_ℝ ≤ ‖u - γ • g θ‖ * ‖e‖ := by
    simpa only [inner_neg_right, norm_neg] using real_inner_le_norm (u - γ • g θ) (-e)
  have hcs_mul : -2 * γ * ⟪u - γ • g θ, e⟫_ℝ ≤ 2 * γ * ‖u‖ * ‖e‖ := by
    calc -2 * γ * ⟪u - γ • g θ, e⟫_ℝ
        = (2 * γ) * (-⟪u - γ • g θ, e⟫_ℝ) := by ring
      _ ≤ (2 * γ) * (‖u - γ • g θ‖ * ‖e‖) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (2 * γ) * (‖u‖ * ‖e‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hfg_le_u (norm_nonneg e)) (by positivity)
      _ = 2 * γ * ‖u‖ * ‖e‖ := by ring
  rw [hsplit, hexp_err]
  linarith

private lemma step_products_le_of_not_subsingleton {μ L γ : ℝ} {F : H → ℝ} {g : H → H}
    (hsub : ¬Subsingleton H) (hL : 0 < L) (hconv : StrongConvexOn univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (2 * L)) :
    μ ≤ L ∧ L * γ ≤ 1 / 2 ∧ μ * γ ≤ 1 / 2 ∧ μ * γ ≤ 1 := by
  have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
  have hμL : μ ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
  have hLγ : L * γ ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hγ hL.le
    have hrhs : L * (1 / (2 * L)) = 1 / 2 := by field_simp [hL.ne']
    linarith
  have hμγ_half : μ * γ ≤ 1 / 2 := by nlinarith
  exact ⟨hμL, hLγ, hμγ_half, by linarith⟩

end PerturbedGradient

section CIAGPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One-step perturbed squared-distance inequality for `CIAG` relative to any global minimizer
`θStar` of `finiteSumObj f` when `0 < μ`, `0 < L`, and `0 ≤ γ ≤ 2 / (μ + L)`. -/
theorem ciagIterGap_succ_le_of_isMinOn {m : ℕ} {μ L γ : ℝ} {f : Fin m → H → ℝ} {θStar : H}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hmin : IsMinOn (finiteSumObj f) univ θStar) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / (μ + L))
    (τ : ℕ → Fin m → ℕ) (θ₀ : H) (k : ℕ) :
    ciagIterGap f τ γ θ₀ θStar (k + 1) ≤
      (1 - 2 * γ * (μ * L / (μ + L))) * ciagIterGap f τ γ θ₀ θStar k +
        γ ^ 2 * ‖ciagGradError f τ γ θ₀ k‖ ^ 2 +
        2 * γ * Real.sqrt (ciagIterGap f τ γ θ₀ θStar k) * ‖ciagGradError f τ γ θ₀ k‖ := by
  rw [sqrt_ciagIterGap, ciagIterGap_def, ciagIterGap_def, ciagIter_succ_eq_sub_grad_add_err]
  exact norm_perturbedGradStep_sub_sq_le hμ hL hconv hsmooth hmin hγ0 hγ
    (ciagIter f τ γ θ₀ k) (ciagGradError f τ γ θ₀ k)

/-- One-step perturbed squared-distance inequality for `CIAG` relative to the unique global
minimizer `optMinimizer (finiteSumObj f)` under `μ`-strong convexity (`0 < μ`), `L`-smoothness
(`0 < L`), and step size `0 ≤ γ ≤ 2 / (μ + L)`. -/
theorem ciagIterGap_succ_le {m : ℕ} {μ L γ : ℝ} {f : Fin m → H → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / (μ + L)) (τ : ℕ → Fin m → ℕ) (θ₀ : H) (k : ℕ) :
    ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f)) (k + 1) ≤
      (1 - 2 * γ * (μ * L / (μ + L))) *
          ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f)) k +
        γ ^ 2 * ‖ciagGradError f τ γ θ₀ k‖ ^ 2 +
        2 * γ * Real.sqrt (ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f)) k) *
          ‖ciagGradError f τ γ θ₀ k‖ :=
  ciagIterGap_succ_le_of_isMinOn hμ hL hconv hsmooth
    (isMinOn_optMinimizer hμ hL hconv hsmooth) hγ0 hγ τ θ₀ k

end CIAGPerturbation

/-! ### 3. Nesterov estimation sequence and A-CIAG perturbation bound -/

section EstimationSequence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Nesterov quadratic estimation sequence `Φ_k(θ)` associated with `A-CIAG` for strong-convexity
parameter `μ` and step size `γ`. -/
def aciagEstFunc {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) (μ : ℝ) :
    ℕ → H → ℝ
  | 0, θ =>
    finiteSumObj f (aciagExtrap f τ γ α θ₀ 0) +
      (μ / 2) * ‖θ - aciagExtrap f τ γ α θ₀ 0‖ ^ 2
  | k + 1, θ =>
    (1 - Real.sqrt (μ * γ)) * aciagEstFunc f τ γ α θ₀ μ k θ +
      Real.sqrt (μ * γ) *
        (finiteSumObj f (aciagExtrap f τ γ α θ₀ k) +
          ⟪aciagGrad f τ γ α θ₀ k, θ - aciagExtrap f τ γ α θ₀ k⟫_ℝ +
          (μ / 2) * ‖θ - aciagExtrap f τ γ α θ₀ k‖ ^ 2)

/-- Defining recursion for `aciagEstFunc`. -/
theorem aciagEstFunc_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (μ : ℝ) (k : ℕ) (θ : H) :
    aciagEstFunc f τ γ α θ₀ μ k θ =
      match k with
      | 0 =>
        finiteSumObj f (aciagExtrap f τ γ α θ₀ 0) +
          (μ / 2) * ‖θ - aciagExtrap f τ γ α θ₀ 0‖ ^ 2
      | n + 1 =>
        (1 - Real.sqrt (μ * γ)) * aciagEstFunc f τ γ α θ₀ μ n θ +
          Real.sqrt (μ * γ) *
            (finiteSumObj f (aciagExtrap f τ γ α θ₀ n) +
              ⟪aciagGrad f τ γ α θ₀ n, θ - aciagExtrap f τ γ α θ₀ n⟫_ℝ +
              (μ / 2) * ‖θ - aciagExtrap f τ γ α θ₀ n‖ ^ 2) := by
  cases k <;> rfl

@[simp, grind =]
theorem aciagEstFunc_zero {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ)
    (θ₀ : H) (μ : ℝ) (θ : H) :
    aciagEstFunc f τ γ α θ₀ μ 0 θ = finiteSumObj f θ₀ + (μ / 2) * ‖θ - θ₀‖ ^ 2 := by
  rw [aciagEstFunc_def, aciagExtrap_zero]

@[simp, grind =]
theorem aciagEstFunc_succ {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ)
    (θ₀ : H) (μ : ℝ) (k : ℕ) (θ : H) :
    aciagEstFunc f τ γ α θ₀ μ (k + 1) θ =
      (1 - Real.sqrt (μ * γ)) * aciagEstFunc f τ γ α θ₀ μ k θ +
        Real.sqrt (μ * γ) *
          (finiteSumObj f (aciagExtrap f τ γ α θ₀ k) +
            ⟪aciagGrad f τ γ α θ₀ k, θ - aciagExtrap f τ γ α θ₀ k⟫_ℝ +
            (μ / 2) * ‖θ - aciagExtrap f τ γ α θ₀ k‖ ^ 2) := rfl

/-- Minimizer sequence `v^k` of the Nesterov estimation quadratic `aciagEstFunc`. -/
def aciagEstVertex {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (μ : ℝ) : ℕ → H
  | 0 => θ₀
  | k + 1 =>
    (1 - Real.sqrt (μ * γ)) • aciagEstVertex f τ γ α θ₀ μ k +
      Real.sqrt (μ * γ) • aciagExtrap f τ γ α θ₀ k -
      Real.sqrt (γ / μ) • aciagGrad f τ γ α θ₀ k

/-- Defining recursion for `aciagEstVertex`. -/
theorem aciagEstVertex_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (μ : ℝ) (k : ℕ) :
    aciagEstVertex f τ γ α θ₀ μ k =
      match k with
      | 0 => θ₀
      | n + 1 =>
        (1 - Real.sqrt (μ * γ)) • aciagEstVertex f τ γ α θ₀ μ n +
          Real.sqrt (μ * γ) • aciagExtrap f τ γ α θ₀ n -
          Real.sqrt (γ / μ) • aciagGrad f τ γ α θ₀ n := by
  cases k <;> rfl

@[simp, grind =]
theorem aciagEstVertex_zero {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ)
    (θ₀ : H) (μ : ℝ) :
    aciagEstVertex f τ γ α θ₀ μ 0 = θ₀ := rfl

@[simp, grind =]
theorem aciagEstVertex_succ {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ)
    (θ₀ : H) (μ : ℝ) (k : ℕ) :
    aciagEstVertex f τ γ α θ₀ μ (k + 1) =
      (1 - Real.sqrt (μ * γ)) • aciagEstVertex f τ γ α θ₀ μ k +
        Real.sqrt (μ * γ) • aciagExtrap f τ γ α θ₀ k -
        Real.sqrt (γ / μ) • aciagGrad f τ γ α θ₀ k := rfl

/-- Minimum value `Φ_k^⋆ = Φ_k(v^k)` of the Nesterov estimation function at step `k`. -/
def aciagEstMin {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) (μ : ℝ)
    (k : ℕ) : ℝ :=
  aciagEstFunc f τ γ α θ₀ μ k (aciagEstVertex f τ γ α θ₀ μ k)

/-- Defining formula for `aciagEstMin`. -/
theorem aciagEstMin_def {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H)
    (μ : ℝ) (k : ℕ) :
    aciagEstMin f τ γ α θ₀ μ k =
      aciagEstFunc f τ γ α θ₀ μ k (aciagEstVertex f τ γ α θ₀ μ k) := rfl

@[simp, grind =]
theorem aciagEstMin_zero {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ) (γ α : ℝ)
    (θ₀ : H) (μ : ℝ) :
    aciagEstMin f τ γ α θ₀ μ 0 = finiteSumObj f θ₀ := by
  simp [aciagEstMin_def]

private lemma aciagEstFunc_eq_of_subsingleton {m : ℕ} {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    {γ α : ℝ} {θ₀ : H} {μ : ℝ} (hsub : Subsingleton H) (n : ℕ) (θ : H) :
    aciagEstFunc f τ γ α θ₀ μ n θ = finiteSumObj f θ₀ := by
  induction n generalizing θ with
  | zero =>
    rw [aciagEstFunc_zero, hsub.elim θ θ₀, sub_self, norm_zero]
    ring
  | succ n ihn =>
    rw [aciagEstFunc_succ, ihn θ, hsub.elim (aciagExtrap f τ γ α θ₀ n) θ₀,
      hsub.elim θ θ₀, sub_self, inner_zero_right, norm_zero]
    ring

private lemma aciagEstMin_eq_of_subsingleton {m : ℕ} {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    {γ α : ℝ} {θ₀ : H} {μ : ℝ} (hsub : Subsingleton H) (n : ℕ) :
    aciagEstMin f τ γ α θ₀ μ n = finiteSumObj f θ₀ :=
  aciagEstFunc_eq_of_subsingleton hsub n _

/-- Canonical vertex-centered quadratic representation
`Φ_k(θ) = Φ_k^⋆ + (μ / 2) * ‖θ - v^k‖ ^ 2` for `0 < μ` and `0 ≤ γ`. -/
theorem aciagEstFunc_eq_min_add_quad {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ)
    {γ : ℝ} (α : ℝ) (θ₀ : H) {μ : ℝ} (hμ : 0 < μ) (hγ0 : 0 ≤ γ) (k : ℕ) (θ : H) :
    aciagEstFunc f τ γ α θ₀ μ k θ =
      aciagEstMin f τ γ α θ₀ μ k + (μ / 2) * ‖θ - aciagEstVertex f τ γ α θ₀ μ k‖ ^ 2 := by
  induction k generalizing θ with
  | zero =>
    rw [aciagEstFunc_zero, aciagEstMin_zero, aciagEstVertex_zero]
  | succ k ih =>
    set s : ℝ := Real.sqrt (μ * γ)
    set ρ : ℝ := 1 - s
    set vk : H := aciagEstVertex f τ γ α θ₀ μ k
    set vk1 : H := aciagEstVertex f τ γ α θ₀ μ (k + 1)
    set xk : H := aciagExtrap f τ γ α θ₀ k
    set gk : H := aciagGrad f τ γ α θ₀ k
    set d : H := θ - vk1
    have hdiff_vk : ‖θ - vk‖ ^ 2 - ‖vk1 - vk‖ ^ 2 = 2 * ⟪vk1 - vk, d⟫_ℝ + ‖d‖ ^ 2 := by
      have hsplit : θ - vk = (vk1 - vk) + d := by dsimp only [d]; abel
      rw [hsplit, norm_add_sq_real]
      ring
    have hdiff_xk : ‖θ - xk‖ ^ 2 - ‖vk1 - xk‖ ^ 2 = 2 * ⟪vk1 - xk, d⟫_ℝ + ‖d‖ ^ 2 := by
      have hsplit : θ - xk = (vk1 - xk) + d := by dsimp only [d]; abel
      rw [hsplit, norm_add_sq_real]
      ring
    have hinner_gk : ⟪gk, θ - xk⟫_ℝ - ⟪gk, vk1 - xk⟫_ℝ = ⟪gk, d⟫_ℝ := by
      rw [← inner_sub_right]
      congr 1
      dsimp only [d]
      abel
    have hfonc : (ρ * μ) • (vk1 - vk) + s • gk + (s * μ) • (vk1 - xk) = 0 := by
      have hvk1 : vk1 = ρ • vk + s • xk - (s / μ) • gk := by
        dsimp only [vk1, vk, xk, gk, ρ, s]
        rw [aciagEstVertex_succ, sqrt_div_eq_sqrt_mul_div hμ hγ0]
      have hmul_div : (s * μ) * (s / μ) = s * s := by field_simp [hμ.ne']
      have hρ_div : (ρ * μ) * (s / μ) = ρ * s := by field_simp [hμ.ne']
      rw [hvk1]
      have h1 : ρ • vk + s • xk - (s / μ) • gk - vk =
          (ρ - 1) • vk + s • xk - (s / μ) • gk := by
        rw [sub_smul ρ 1 vk, one_smul]
        abel
      have h2 : ρ • vk + s • xk - (s / μ) • gk - xk =
          ρ • vk + (s - 1) • xk - (s / μ) • gk := by
        rw [sub_smul s 1 xk, one_smul]
        abel
      rw [h1, h2]
      simp only [smul_sub, smul_add, smul_smul, hρ_div, hmul_div]
      have hc1 : ρ * μ * (ρ - 1) + s * μ * ρ = 0 := by dsimp only [ρ]; ring
      have hc2 : ρ * μ * s + s * μ * (s - 1) = 0 := by dsimp only [ρ]; ring
      have hc3 : -(ρ * s) + s - s * s = 0 := by dsimp only [ρ]; ring
      have hcomb : ((ρ * μ * (ρ - 1)) • vk + (ρ * μ * s) • xk - (ρ * s) • gk) + s • gk +
            ((s * μ * ρ) • vk + (s * μ * (s - 1)) • xk - (s * s) • gk) =
          (ρ * μ * (ρ - 1) + s * μ * ρ) • vk + (ρ * μ * s + s * μ * (s - 1)) • xk +
            (-(ρ * s) + s - s * s) • gk := by
        simp only [add_smul, sub_smul, neg_smul]
        abel
      rw [hcomb, hc1, hc2, hc3, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
    have hlin_zero : ρ * μ * ⟪vk1 - vk, d⟫_ℝ + s * ⟪gk, d⟫_ℝ + s * μ * ⟪vk1 - xk, d⟫_ℝ = 0 := by
      have h := congrArg (fun u : H ↦ ⟪u, d⟫_ℝ) hfonc
      simpa only [inner_add_left, real_inner_smul_left, inner_zero_left] using h
    have hmin_eq : aciagEstMin f τ γ α θ₀ μ (k + 1) = aciagEstFunc f τ γ α θ₀ μ (k + 1) vk1 := rfl
    rw [hmin_eq, aciagEstFunc_succ, aciagEstFunc_succ, ih θ, ih vk1]
    have hsum_ρs : ρ + s = 1 := sub_add_cancel 1 s
    have hdiff_eq :
        (ρ * (aciagEstMin f τ γ α θ₀ μ k + μ / 2 * ‖θ - vk‖ ^ 2) +
            s * (finiteSumObj f xk + ⟪gk, θ - xk⟫_ℝ + μ / 2 * ‖θ - xk‖ ^ 2)) -
          (ρ * (aciagEstMin f τ γ α θ₀ μ k + μ / 2 * ‖vk1 - vk‖ ^ 2) +
            s * (finiteSumObj f xk + ⟪gk, vk1 - xk⟫_ℝ + μ / 2 * ‖vk1 - xk‖ ^ 2)) =
        ρ * (μ / 2) * (‖θ - vk‖ ^ 2 - ‖vk1 - vk‖ ^ 2) +
          s * (⟪gk, θ - xk⟫_ℝ - ⟪gk, vk1 - xk⟫_ℝ) +
          s * (μ / 2) * (‖θ - xk‖ ^ 2 - ‖vk1 - xk‖ ^ 2) := by
      ring
    have hrhs : ρ * (μ / 2) * (‖θ - vk‖ ^ 2 - ‖vk1 - vk‖ ^ 2) +
          s * (⟪gk, θ - xk⟫_ℝ - ⟪gk, vk1 - xk⟫_ℝ) +
          s * (μ / 2) * (‖θ - xk‖ ^ 2 - ‖vk1 - xk‖ ^ 2) =
        (μ / 2) * ‖d‖ ^ 2 := by
      rw [hdiff_vk, hdiff_xk, hinner_gk]
      calc ρ * (μ / 2) * (2 * ⟪vk1 - vk, d⟫_ℝ + ‖d‖ ^ 2) + s * ⟪gk, d⟫_ℝ +
              s * (μ / 2) * (2 * ⟪vk1 - xk, d⟫_ℝ + ‖d‖ ^ 2)
          = (ρ * μ * ⟪vk1 - vk, d⟫_ℝ + s * ⟪gk, d⟫_ℝ + s * μ * ⟪vk1 - xk, d⟫_ℝ) +
              (ρ + s) * (μ / 2) * ‖d‖ ^ 2 := by ring
        _ = (μ / 2) * ‖d‖ ^ 2 := by rw [hlin_zero, hsum_ρs, zero_add, one_mul]
    dsimp only [ρ, s, vk, vk1, xk, gk, d] at hdiff_eq hrhs
    linarith

/-- For `0 < μ` and `0 ≤ γ`, `aciagEstMin` globally lower bounds `aciagEstFunc`. -/
theorem aciagEstMin_le_aciagEstFunc {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ)
    {γ : ℝ} (α : ℝ) (θ₀ : H) {μ : ℝ} (hμ : 0 < μ) (hγ0 : 0 ≤ γ) (k : ℕ) (θ : H) :
    aciagEstMin f τ γ α θ₀ μ k ≤ aciagEstFunc f τ γ α θ₀ μ k θ := by
  rw [aciagEstFunc_eq_min_add_quad f τ α θ₀ hμ hγ0 k θ]
  have hnn : 0 ≤ (μ / 2) * ‖θ - aciagEstVertex f τ γ α θ₀ μ k‖ ^ 2 := by positivity
  linarith

/-- For `0 < μ` and `0 ≤ γ`, `aciagEstVertex` globally minimizes `aciagEstFunc` on `Set.univ`. -/
theorem isMinOn_aciagEstVertex {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ)
    {γ : ℝ} (α : ℝ) (θ₀ : H) {μ : ℝ} (hμ : 0 < μ) (hγ0 : 0 ≤ γ) (k : ℕ) :
    IsMinOn (aciagEstFunc f τ γ α θ₀ μ k) univ (aciagEstVertex f τ γ α θ₀ μ k) :=
  fun θ _ ↦ aciagEstMin_le_aciagEstFunc f τ α θ₀ hμ hγ0 k θ

/-- Inductive identity relating the estimation-sequence vertex `v^k` to the extrapolated and
primary iterates of `A-CIAG` when `α = (1 - √(μ γ)) / (1 + √(μ γ))`:
`v^k - θ_ex^k = (√(μ γ))⁻¹ • (θ_ex^k - θ^k)`. -/
theorem aciagEstVertex_sub_extrap {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ)
    {γ α : ℝ} (θ₀ : H) {μ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ)
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ))) (k : ℕ) :
    aciagEstVertex f τ γ α θ₀ μ k - aciagExtrap f τ γ α θ₀ k =
      (Real.sqrt (μ * γ))⁻¹ • (aciagExtrap f τ γ α θ₀ k - aciagIter f τ γ α θ₀ k) := by
  set s : ℝ := Real.sqrt (μ * γ)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (mul_pos hμ hγ0)
  have h1s_pos : 0 < 1 + s := by linarith
  induction k with
  | zero =>
    simp
  | succ k ih =>
    set ρ : ℝ := 1 - s
    set vk : H := aciagEstVertex f τ γ α θ₀ μ k
    set xk : H := aciagExtrap f τ γ α θ₀ k
    set xk1 : H := aciagExtrap f τ γ α θ₀ (k + 1)
    set θk : H := aciagIter f τ γ α θ₀ k
    set θk1 : H := aciagIter f τ γ α θ₀ (k + 1)
    set gk : H := aciagGrad f τ γ α θ₀ k
    have hs_ih : s • (vk - xk) = xk - θk := by
      rw [ih, smul_inv_smul₀ hs_pos.ne']
    have hs_step :
        s • (aciagEstVertex f τ γ α θ₀ μ (k + 1) - xk1) = xk1 - θk1 := by
      have hv_sub : aciagEstVertex f τ γ α θ₀ μ (k + 1) - xk1 =
          ρ • (vk - xk) + xk - Real.sqrt (γ / μ) • gk - xk1 := by
        rw [aciagEstVertex_succ]
        change ρ • vk + s • xk - Real.sqrt (γ / μ) • gk - xk1 = _
        have hsx : s • xk = xk - ρ • xk := by
          rw [show s = 1 - ρ by dsimp only [ρ]; ring, sub_smul 1 ρ xk, one_smul]
        rw [hsx, smul_sub]
        abel
      have hsmul :
          s • (ρ • (vk - xk) + xk - Real.sqrt (γ / μ) • gk - xk1) =
            ρ • (s • (vk - xk)) + s • xk - (s * Real.sqrt (γ / μ)) • gk - s • xk1 := by
        simp only [smul_sub, smul_add, smul_smul]
        rw [mul_comm s ρ]
      have hiter : xk - γ • gk = θk1 := (aciagIter_succ f τ γ α θ₀ k).symm
      have hextrap_diff : xk1 - θk1 = α • (θk1 - θk) := by
        dsimp only [xk1, θk1, θk]
        rw [aciagExtrap_succ, add_sub_cancel_left]
      have hα_mul : (1 + s) * α = ρ := by
        rw [hα]
        dsimp only [ρ, s]
        exact mul_div_cancel₀ _ h1s_pos.ne'
      have hρ_diff : ρ • (θk1 - θk) = (1 + s) • (xk1 - θk1) := by
        rw [hextrap_diff, smul_smul, hα_mul]
      rw [hv_sub, hsmul, hs_ih, mul_sqrt_div_eq hμ hγ0.le]
      have hrearr : ρ • (xk - θk) + s • xk - γ • gk - s • xk1 =
          (xk - γ • gk) - ρ • θk - s • xk1 := by
        have h1 : ρ • xk + s • xk = xk := by
          rw [← add_smul, show ρ + s = 1 from sub_add_cancel 1 s, one_smul]
        rw [smul_sub]
        calc (ρ • xk - ρ • θk + s • xk) - γ • gk - s • xk1
            = (ρ • xk + s • xk) - γ • gk - ρ • θk - s • xk1 := by abel
          _ = (xk - γ • gk) - ρ • θk - s • xk1 := by rw [h1]
      rw [hrearr, hiter]
      have hrearr2 : θk1 - ρ • θk - s • xk1 = ρ • (θk1 - θk) - s • (xk1 - θk1) := by
        have h1 : θk1 = ρ • θk1 + s • θk1 := by
          rw [← add_smul, show ρ + s = 1 from sub_add_cancel 1 s, one_smul]
        conv_lhs => rw [h1]
        rw [smul_sub, smul_sub]
        abel
      rw [hrearr2, hρ_diff, add_smul, one_smul]
      abel
    rw [← hs_step, inv_smul_smul₀ hs_pos.ne']

/-- Pointwise upper bound on `Φ_{k+1}(θ) - F(θ)` along the `A-CIAG` estimation sequence under
`μ`-strong convexity, `L`-smoothness, and `μ * γ ≤ 1`. -/
theorem aciagEstFunc_sub_le {m : ℕ} {μ L γ α : ℝ} {f : Fin m → H → ℝ}
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hμγ : μ * γ ≤ 1) (τ : ℕ → Fin m → ℕ) (θ₀ θ : H) (k : ℕ) :
    aciagEstFunc f τ γ α θ₀ μ (k + 1) θ - finiteSumObj f θ ≤
      (1 - Real.sqrt (μ * γ)) ^ (k + 1) *
          (aciagEstFunc f τ γ α θ₀ μ 0 θ - finiteSumObj f θ) +
        ∑ ℓ ∈ Finset.Icc 0 k,
          (1 - Real.sqrt (μ * γ)) ^ (k - ℓ) * Real.sqrt (μ * γ) *
            ⟪aciagGradError f τ γ α θ₀ ℓ, θ - aciagExtrap f τ γ α θ₀ ℓ⟫_ℝ := by
  set F : H → ℝ := finiteSumObj f
  set s : ℝ := Real.sqrt (μ * γ)
  set ρ : ℝ := 1 - s
  have hρ : 0 ≤ ρ := one_sub_sqrt_le_nonneg hμγ
  let Δ : ℕ → ℝ := fun n ↦ aciagEstFunc f τ γ α θ₀ μ n θ - F θ
  let B : ℕ → ℝ := fun n ↦ s * ⟪aciagGradError f τ γ α θ₀ n, θ - aciagExtrap f τ γ α θ₀ n⟫_ℝ
  have hstep : ∀ n : ℕ, Δ (n + 1) ≤ ρ * Δ n + B n := by
    intro n
    set xn : H := aciagExtrap f τ γ α θ₀ n
    have hsc : F xn + ⟪gradient F xn, θ - xn⟫_ℝ + μ / 2 * ‖θ - xn‖ ^ 2 ≤ F θ :=
      hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xn) θ
    have hmul : s * (F xn + ⟪gradient F xn, θ - xn⟫_ℝ + μ / 2 * ‖θ - xn‖ ^ 2) ≤ s * F θ :=
      mul_le_mul_of_nonneg_left hsc (Real.sqrt_nonneg _)
    dsimp only [Δ, B]
    rw [aciagEstFunc_succ, aciagGrad_eq_grad_add_err, inner_add_left]
    dsimp only [F, s, ρ, xn] at hmul ⊢
    linarith
  simpa only [Δ, B, mul_assoc] using linear_rec_succ_le hρ hstep k

/-- Upper bound on `Φ_{k+1}^⋆ - F(θStar)` relative to any global minimizer `θStar` of
`finiteSumObj f` for `0 < μ`, `0 ≤ γ`, and `μ * γ ≤ 1`. -/
theorem aciagEstMin_sub_le_of_isMinOn {m : ℕ} {μ L γ α : ℝ} {f : Fin m → H → ℝ} {θStar : H}
    (hμ : 0 < μ) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hmin : IsMinOn (finiteSumObj f) univ θStar) (hγ0 : 0 ≤ γ) (hμγ : μ * γ ≤ 1)
    (τ : ℕ → Fin m → ℕ) (θ₀ : H) (k : ℕ) :
    aciagEstMin f τ γ α θ₀ μ (k + 1) - finiteSumObj f θStar ≤
      2 * (1 - Real.sqrt (μ * γ)) ^ (k + 1) * aciagFuncGap f τ γ α θ₀ θStar 0 +
        ∑ ℓ ∈ Finset.Icc 0 k,
          (1 - Real.sqrt (μ * γ)) ^ (k - ℓ) * Real.sqrt (μ * γ) *
            ⟪aciagGradError f τ γ α θ₀ ℓ, θStar - aciagExtrap f τ γ α θ₀ ℓ⟫_ℝ := by
  have hmin_le : aciagEstMin f τ γ α θ₀ μ (k + 1) ≤ aciagEstFunc f τ γ α θ₀ μ (k + 1) θStar :=
    aciagEstMin_le_aciagEstFunc f τ α θ₀ hμ hγ0 (k + 1) θStar
  have hclaim := aciagEstFunc_sub_le (α := α) hconv hsmooth hμγ τ θ₀ θStar k
  have hquad : μ / 2 * ‖θStar - θ₀‖ ^ 2 ≤ finiteSumObj f θ₀ - finiteSumObj f θStar := by
    rw [norm_sub_rev]
    exact hconv.half_mul_norm_sub_sq_le_of_isMin hmin θ₀
  have hinit : aciagEstFunc f τ γ α θ₀ μ 0 θStar - finiteSumObj f θStar ≤
      2 * aciagFuncGap f τ γ α θ₀ θStar 0 := by
    rw [aciagEstFunc_zero, aciagFuncGap_zero]
    linarith
  have hρ_pow : 0 ≤ (1 - Real.sqrt (μ * γ)) ^ (k + 1) :=
    pow_nonneg (one_sub_sqrt_le_nonneg hμγ) _
  have hinit_mul :
      (1 - Real.sqrt (μ * γ)) ^ (k + 1) *
          (aciagEstFunc f τ γ α θ₀ μ 0 θStar - finiteSumObj f θStar) ≤
        2 * (1 - Real.sqrt (μ * γ)) ^ (k + 1) * aciagFuncGap f τ γ α θ₀ θStar 0 := by
    calc (1 - Real.sqrt (μ * γ)) ^ (k + 1) *
            (aciagEstFunc f τ γ α θ₀ μ 0 θStar - finiteSumObj f θStar)
        ≤ (1 - Real.sqrt (μ * γ)) ^ (k + 1) * (2 * aciagFuncGap f τ γ α θ₀ θStar 0) :=
          mul_le_mul_of_nonneg_left hinit hρ_pow
      _ = 2 * (1 - Real.sqrt (μ * γ)) ^ (k + 1) * aciagFuncGap f τ γ α θ₀ θStar 0 := by ring
  linarith

/-- Upper bound on `Φ_{k+1}^⋆ - F(optMinimizer F)` under `0 < μ`, `0 < L`, `0 ≤ γ`, and
`γ ≤ 1 / (2 * L)`. -/
theorem aciagEstMin_sub_le {m : ℕ} {μ L γ α : ℝ} {f : Fin m → H → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (2 * L)) (τ : ℕ → Fin m → ℕ) (θ₀ : H) (k : ℕ) :
    aciagEstMin f τ γ α θ₀ μ (k + 1) - finiteSumObj f (optMinimizer (finiteSumObj f)) ≤
      2 * (1 - Real.sqrt (μ * γ)) ^ (k + 1) *
          aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0 +
        ∑ ℓ ∈ Finset.Icc 0 k,
          (1 - Real.sqrt (μ * γ)) ^ (k - ℓ) * Real.sqrt (μ * γ) *
            ⟪aciagGradError f τ γ α θ₀ ℓ,
              optMinimizer (finiteSumObj f) - aciagExtrap f τ γ α θ₀ ℓ⟫_ℝ := by
  by_cases hsub : Subsingleton H
  · rw [aciagEstMin_eq_of_subsingleton hsub, aciagFuncGap_zero,
      hsub.elim (optMinimizer (finiteSumObj f)) θ₀, sub_self, mul_zero, zero_add]
    refine Finset.sum_nonneg fun ℓ _ ↦ ?_
    rw [hsub.elim (aciagExtrap f τ γ α θ₀ ℓ) θ₀, sub_self, inner_zero_right, mul_zero]
  · obtain ⟨_, _, _, hμγ⟩ :=
      step_products_le_of_not_subsingleton hsub hL hconv hsmooth hγ0 hγ
    exact aciagEstMin_sub_le_of_isMinOn hμ hconv hsmooth
      (isMinOn_optMinimizer hμ hL hconv hsmooth) hγ0 hμγ τ θ₀ k

/-- Exact one-step recursion for the estimation-sequence minimum `aciagEstMin` when `0 < μ`,
`0 < γ`, and `α = (1 - √(μ γ)) / (1 + √(μ γ))`. -/
theorem aciagEstMin_succ_eq {m : ℕ} (f : Fin m → H → ℝ) (τ : ℕ → Fin m → ℕ)
    {γ α : ℝ} (θ₀ : H) {μ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ)
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ))) (k : ℕ) :
    aciagEstMin f τ γ α θ₀ μ (k + 1) =
      (1 - Real.sqrt (μ * γ)) * aciagEstMin f τ γ α θ₀ μ k +
        Real.sqrt (μ * γ) * finiteSumObj f (aciagExtrap f τ γ α θ₀ k) +
        (μ / 2) * ((1 - Real.sqrt (μ * γ)) / Real.sqrt (μ * γ)) *
          ‖aciagExtrap f τ γ α θ₀ k - aciagIter f τ γ α θ₀ k‖ ^ 2 -
        (γ / 2) * ‖aciagGrad f τ γ α θ₀ k‖ ^ 2 -
        (1 - Real.sqrt (μ * γ)) *
          ⟪aciagGrad f τ γ α θ₀ k,
            aciagIter f τ γ α θ₀ k - aciagExtrap f τ γ α θ₀ k⟫_ℝ := by
  set s : ℝ := Real.sqrt (μ * γ)
  set ρ : ℝ := 1 - s
  set vk : H := aciagEstVertex f τ γ α θ₀ μ k
  set vk1 : H := aciagEstVertex f τ γ α θ₀ μ (k + 1)
  set xk : H := aciagExtrap f τ γ α θ₀ k
  set θk : H := aciagIter f τ γ α θ₀ k
  set gk : H := aciagGrad f τ γ α θ₀ k
  have hs_pos : 0 < s := Real.sqrt_pos.2 (mul_pos hμ hγ0)
  have hs_sq : s ^ 2 = μ * γ := Real.sq_sqrt (mul_pos hμ hγ0).le
  have hway1 : aciagEstFunc f τ γ α θ₀ μ (k + 1) xk =
      ρ * (aciagEstMin f τ γ α θ₀ μ k + (μ / 2) * ‖xk - vk‖ ^ 2) + s * finiteSumObj f xk := by
    rw [aciagEstFunc_succ, aciagEstFunc_eq_min_add_quad f τ α θ₀ hμ hγ0.le k xk]
    dsimp only [ρ, s, vk, xk, gk]
    rw [sub_self, inner_zero_right, norm_zero]
    ring
  have hway2 : aciagEstFunc f τ γ α θ₀ μ (k + 1) xk =
      aciagEstMin f τ γ α θ₀ μ (k + 1) + (μ / 2) * ‖xk - vk1‖ ^ 2 :=
    aciagEstFunc_eq_min_add_quad f τ α θ₀ hμ hγ0.le (k + 1) xk
  have hxk_vk1 : xk - vk1 = ρ • (xk - vk) + (s / μ) • gk := by
    have hvk1_eq : vk1 = ρ • vk + s • xk - (s / μ) • gk := by
      dsimp only [vk1, vk, xk, gk, ρ, s]
      rw [aciagEstVertex_succ, sqrt_div_eq_sqrt_mul_div hμ hγ0.le]
    have hsx : s • xk = xk - ρ • xk := by
      rw [show s = 1 - ρ by dsimp only [ρ]; ring, sub_smul 1 ρ xk, one_smul]
    rw [hvk1_eq, hsx, smul_sub]
    abel
  have hnorm_vk1 : (μ / 2) * ‖xk - vk1‖ ^ 2 =
      (μ / 2) * ρ ^ 2 * ‖xk - vk‖ ^ 2 + ρ * s * ⟪gk, xk - vk⟫_ℝ + (γ / 2) * ‖gk‖ ^ 2 := by
    have h1 : ‖ρ • (xk - vk) + (s / μ) • gk‖ ^ 2 =
        ρ ^ 2 * ‖xk - vk‖ ^ 2 + 2 * ρ * (s / μ) * ⟪gk, xk - vk⟫_ℝ +
          (s / μ) ^ 2 * ‖gk‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (xk - vk) gk]
      ring
    rw [hxk_vk1, h1]
    have hc1 : (μ / 2) * (2 * ρ * (s / μ)) = ρ * s := by field_simp [hμ.ne']
    have hc2 : (μ / 2) * (s / μ) ^ 2 = γ / 2 := by
      rw [div_pow, hs_sq]
      field_simp [hμ.ne']
    calc (μ / 2) * (ρ ^ 2 * ‖xk - vk‖ ^ 2 + 2 * ρ * (s / μ) * ⟪gk, xk - vk⟫_ℝ +
            (s / μ) ^ 2 * ‖gk‖ ^ 2)
        = (μ / 2) * ρ ^ 2 * ‖xk - vk‖ ^ 2 + ((μ / 2) * (2 * ρ * (s / μ))) * ⟪gk, xk - vk⟫_ℝ +
            ((μ / 2) * (s / μ) ^ 2) * ‖gk‖ ^ 2 := by ring
      _ = (μ / 2) * ρ ^ 2 * ‖xk - vk‖ ^ 2 + ρ * s * ⟪gk, xk - vk⟫_ℝ + (γ / 2) * ‖gk‖ ^ 2 := by
          rw [hc1, hc2]
  have hvk_eq : xk - vk = s⁻¹ • (θk - xk) := by
    have hsub := aciagEstVertex_sub_extrap f τ θ₀ hμ hγ0 hα k
    dsimp only [vk, xk, θk, s] at hsub ⊢
    calc xk - vk = -(vk - xk) := by abel
      _ = -(s⁻¹ • (xk - θk)) := by rw [hsub]
      _ = s⁻¹ • (θk - xk) := by rw [← smul_neg, neg_sub]
  have hnorm_vk : (μ / 2) * (ρ - ρ ^ 2) * ‖xk - vk‖ ^ 2 =
      (μ / 2) * (ρ / s) * ‖xk - θk‖ ^ 2 := by
    have hρ2 : ρ - ρ ^ 2 = ρ * s := by dsimp only [ρ]; ring
    rw [hρ2, hvk_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le), mul_pow,
      norm_sub_rev θk xk]
    field_simp [hs_pos.ne']
  have hinner_vk : s * ⟪gk, xk - vk⟫_ℝ = ⟪gk, θk - xk⟫_ℝ := by
    rw [hvk_eq, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  have hsolve : aciagEstMin f τ γ α θ₀ μ (k + 1) =
      ρ * aciagEstMin f τ γ α θ₀ μ k + s * finiteSumObj f xk +
        (μ / 2) * (ρ - ρ ^ 2) * ‖xk - vk‖ ^ 2 - (γ / 2) * ‖gk‖ ^ 2 -
        ρ * (s * ⟪gk, xk - vk⟫_ℝ) := by
    linarith [hway1, hway2, hnorm_vk1]
  rw [hsolve, hnorm_vk, hinner_vk]

/-- One-step bound on `F(θ^{k+1}) - Φ_{k+1}^⋆` in the presence of gradient surrogate errors under
`0 < μ`, `0 < L`, `0 < γ ≤ 1 / (2 * L)`, and `α = (1 - √(μ γ)) / (1 + √(μ γ))`. -/
theorem aciagIter_sub_aciagEstMin_succ_le {m : ℕ} {μ L γ α : ℝ} {f : Fin m → H → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (2 * L))
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ)))
    (τ : ℕ → Fin m → ℕ) (θ₀ : H) (k : ℕ) :
    finiteSumObj f (aciagIter f τ γ α θ₀ (k + 1)) - aciagEstMin f τ γ α θ₀ μ (k + 1) ≤
      (1 - Real.sqrt (μ * γ)) *
          (finiteSumObj f (aciagIter f τ γ α θ₀ k) - aciagEstMin f τ γ α θ₀ μ k +
            ⟪aciagGradError f τ γ α θ₀ k,
              aciagIter f τ γ α θ₀ k - aciagExtrap f τ γ α θ₀ k⟫_ℝ) -
        (μ / 2) * ((1 - μ * γ) / Real.sqrt (μ * γ)) *
          ‖aciagExtrap f τ γ α θ₀ k - aciagIter f τ γ α θ₀ k‖ ^ 2 +
        γ * ‖aciagGradError f τ γ α θ₀ k‖ ^ 2 := by
  by_cases hsub : Subsingleton H
  · rw [aciagEstMin_eq_of_subsingleton hsub, aciagEstMin_eq_of_subsingleton hsub,
      hsub.elim (aciagIter f τ γ α θ₀ (k + 1)) θ₀, hsub.elim (aciagIter f τ γ α θ₀ k) θ₀,
      hsub.elim (aciagExtrap f τ γ α θ₀ k) θ₀, hsub.elim (aciagGradError f τ γ α θ₀ k) 0]
    simp
  · obtain ⟨_, hLγ, _, hμγ⟩ :=
      step_products_le_of_not_subsingleton hsub hL hconv hsmooth hγ0.le hγ
    set F : H → ℝ := finiteSumObj f
    set s : ℝ := Real.sqrt (μ * γ)
    set ρ : ℝ := 1 - s
    set xk : H := aciagExtrap f τ γ α θ₀ k
    set θk : H := aciagIter f τ γ α θ₀ k
    set gk : H := aciagGrad f τ γ α θ₀ k
    set ek : H := aciagGradError f τ γ α θ₀ k
    set uk : H := gradient F xk
    have hs_pos : 0 < s := Real.sqrt_pos.2 (mul_pos hμ hγ0)
    have hs_sq : s ^ 2 = μ * γ := Real.sq_sqrt (mul_pos hμ hγ0).le
    have hρ_nn : 0 ≤ ρ := one_sub_sqrt_le_nonneg hμγ
    have hdesc : F (aciagIter f τ γ α θ₀ (k + 1)) ≤
        F xk - γ * ⟪uk, gk⟫_ℝ + L / 2 * γ ^ 2 * ‖gk‖ ^ 2 := by
      rw [aciagIter_succ]
      exact hsmooth.apply_sub_smul_le xk gk γ
    have hphistar := aciagEstMin_succ_eq f τ θ₀ hμ hγ0 hα k
    have hg_split : gk = uk + ek := aciagGrad_eq_grad_add_err f τ γ α θ₀ k
    have hstep_b : F (aciagIter f τ γ α θ₀ (k + 1)) - aciagEstMin f τ γ α θ₀ μ (k + 1) ≤
        ρ * (F xk + ⟪uk, θk - xk⟫_ℝ - aciagEstMin f τ γ α θ₀ μ k + ⟪ek, θk - xk⟫_ℝ) -
          (μ / 2) * (ρ / s) * ‖xk - θk‖ ^ 2 +
          ((γ / 2) * (1 + L * γ) * ‖gk‖ ^ 2 - γ * ⟪uk, gk⟫_ℝ) := by
      have hgk_in : ⟪gk, θk - xk⟫_ℝ = ⟪uk, θk - xk⟫_ℝ + ⟪ek, θk - xk⟫_ℝ := by
        rw [hg_split, inner_add_left]
      have hgk_sq_alg : L / 2 * γ ^ 2 * ‖gk‖ ^ 2 + (γ / 2) * ‖gk‖ ^ 2 =
          (γ / 2) * (1 + L * γ) * ‖gk‖ ^ 2 := by ring
      have hρ_in : (1 - s) * (F xk + ⟪uk, θk - xk⟫_ℝ - aciagEstMin f τ γ α θ₀ μ k +
            ⟪ek, θk - xk⟫_ℝ) =
          F xk - s * F xk + (1 - s) * ⟪gk, θk - xk⟫_ℝ -
            (1 - s) * aciagEstMin f τ γ α θ₀ μ k := by
        rw [hgk_in]
        ring
      dsimp only [F, s, ρ, xk, θk, gk, ek, uk] at hdesc hgk_sq_alg hρ_in ⊢
      linarith [hdesc, hphistar, hgk_sq_alg, hρ_in]
    have hsc : F xk + ⟪uk, θk - xk⟫_ℝ ≤ F θk - (μ / 2) * ‖xk - θk‖ ^ 2 := by
      have h := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xk) θk
      rw [norm_sub_rev θk xk] at h
      linarith
    have hsc_mul :
        ρ * (F xk + ⟪uk, θk - xk⟫_ℝ - aciagEstMin f τ γ α θ₀ μ k + ⟪ek, θk - xk⟫_ℝ) ≤
          ρ * (F θk - aciagEstMin f τ γ α θ₀ μ k + ⟪ek, θk - xk⟫_ℝ) -
            (μ / 2) * ρ * ‖xk - θk‖ ^ 2 := by
      have hle : F xk + ⟪uk, θk - xk⟫_ℝ - aciagEstMin f τ γ α θ₀ μ k + ⟪ek, θk - xk⟫_ℝ ≤
          (F θk - aciagEstMin f τ γ α θ₀ μ k + ⟪ek, θk - xk⟫_ℝ) -
            (μ / 2) * ‖xk - θk‖ ^ 2 := by linarith
      have hm := mul_le_mul_of_nonneg_left hle hρ_nn
      linarith
    have hcoeff_id : ρ + ρ / s = (1 - μ * γ) / s := by
      have hnum : ρ * s + ρ = 1 - s ^ 2 := by dsimp only [ρ]; ring
      rw [← hs_sq, ← hnum]
      field_simp [hs_pos.ne']
    have hstep_e : (γ / 2) * (1 + L * γ) * ‖gk‖ ^ 2 - γ * ⟪uk, gk⟫_ℝ ≤ γ * ‖ek‖ ^ 2 := by
      have hgk_sq : ‖gk‖ ^ 2 = ‖uk‖ ^ 2 + 2 * ⟪uk, ek⟫_ℝ + ‖ek‖ ^ 2 := by
        rw [hg_split, norm_add_sq_real]
      have huk_gk : ⟪uk, gk⟫_ℝ = ‖uk‖ ^ 2 + ⟪uk, ek⟫_ℝ := by
        rw [hg_split, inner_add_right, real_inner_self_eq_norm_sq]
      have hyoung : 2 * ⟪uk, ek⟫_ℝ ≤ ‖uk‖ ^ 2 + ‖ek‖ ^ 2 := by
        have hnn : 0 ≤ ‖uk - ek‖ ^ 2 := sq_nonneg _
        rw [norm_sub_sq_real] at hnn
        linarith
      have hyoung_mul : L * γ ^ 2 * ⟪uk, ek⟫_ℝ ≤ (L * γ ^ 2 / 2) * (‖uk‖ ^ 2 + ‖ek‖ ^ 2) := by
        have hnn : 0 ≤ L * γ ^ 2 / 2 := by positivity
        have hm := mul_le_mul_of_nonneg_left hyoung hnn
        linarith
      have hu_nonpos : (-γ / 2 + L * γ ^ 2) * ‖uk‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
      have he_le : (γ / 2 + L * γ ^ 2) * ‖ek‖ ^ 2 ≤ γ * ‖ek‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      rw [hgk_sq, huk_gk]
      linarith
    calc F (aciagIter f τ γ α θ₀ (k + 1)) - aciagEstMin f τ γ α θ₀ μ (k + 1)
        ≤ ρ * (F θk - aciagEstMin f τ γ α θ₀ μ k + ⟪ek, θk - xk⟫_ℝ) -
            (μ / 2) * (ρ + ρ / s) * ‖xk - θk‖ ^ 2 + γ * ‖ek‖ ^ 2 := by
          linarith [hstep_b, hsc_mul, hstep_e]
      _ = ρ * (F θk - aciagEstMin f τ γ α θ₀ μ k + ⟪ek, θk - xk⟫_ℝ) -
            (μ / 2) * ((1 - μ * γ) / s) * ‖xk - θk‖ ^ 2 + γ * ‖ek‖ ^ 2 := by
          rw [hcoeff_id]

/-- Recursive sum upper bound on `F(θ^{k+1}) - Φ_{k+1}^⋆` establishing the lower bound on
`Φ_{k+1}^⋆` in the presence of gradient errors. -/
theorem aciagIter_sub_aciagEstMin_le_sum {m : ℕ} {μ L γ α : ℝ} {f : Fin m → H → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (2 * L))
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ)))
    (τ : ℕ → Fin m → ℕ) (θ₀ : H) (k : ℕ) :
    finiteSumObj f (aciagIter f τ γ α θ₀ (k + 1)) - aciagEstMin f τ γ α θ₀ μ (k + 1) ≤
      ∑ ℓ ∈ Finset.Icc 0 k,
        (1 - Real.sqrt (μ * γ)) ^ (k - ℓ) *
          ((1 - Real.sqrt (μ * γ)) *
              ⟪aciagGradError f τ γ α θ₀ ℓ,
                aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ⟫_ℝ +
            γ * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 -
            (μ / 2) * ((1 - μ * γ) / Real.sqrt (μ * γ)) *
              ‖aciagExtrap f τ γ α θ₀ ℓ - aciagIter f τ γ α θ₀ ℓ‖ ^ 2) := by
  by_cases hsub : Subsingleton H
  · rw [aciagEstMin_eq_of_subsingleton hsub, hsub.elim (aciagIter f τ γ α θ₀ (k + 1)) θ₀,
      sub_self]
    refine Finset.sum_nonneg fun ℓ _ ↦ ?_
    rw [hsub.elim (aciagIter f τ γ α θ₀ ℓ) θ₀, hsub.elim (aciagExtrap f τ γ α θ₀ ℓ) θ₀,
      hsub.elim (aciagGradError f τ γ α θ₀ ℓ) 0]
    simp
  · obtain ⟨_, _, _, hμγ⟩ :=
      step_products_le_of_not_subsingleton hsub hL hconv hsmooth hγ0.le hγ
    set ρ : ℝ := 1 - Real.sqrt (μ * γ)
    have hρ : 0 ≤ ρ := one_sub_sqrt_le_nonneg hμγ
    let Δ : ℕ → ℝ := fun n ↦ finiteSumObj f (aciagIter f τ γ α θ₀ n) - aciagEstMin f τ γ α θ₀ μ n
    let B : ℕ → ℝ := fun n ↦
      ρ * ⟪aciagGradError f τ γ α θ₀ n,
          aciagIter f τ γ α θ₀ n - aciagExtrap f τ γ α θ₀ n⟫_ℝ +
        γ * ‖aciagGradError f τ γ α θ₀ n‖ ^ 2 -
        (μ / 2) * ((1 - μ * γ) / Real.sqrt (μ * γ)) *
          ‖aciagExtrap f τ γ α θ₀ n - aciagIter f τ γ α θ₀ n‖ ^ 2
    have hΔ0 : Δ 0 = 0 := by simp [Δ]
    have hstep : ∀ n : ℕ, Δ (n + 1) ≤ ρ * Δ n + B n := fun n ↦ by
      have h := aciagIter_sub_aciagEstMin_succ_le hμ hL hconv hsmooth hγ0 hγ hα τ θ₀ n
      dsimp only [Δ, B, ρ]
      linarith
    have hrec := linear_rec_succ_le hρ hstep k
    rw [hΔ0, mul_zero, zero_add] at hrec
    exact hrec

/-- Sharp perturbed accelerated-gradient optimality-gap bound for `A-CIAG` relative to any global
minimizer `θStar` of `finiteSumObj f`, keeping the exact quadratic error coefficient
`γ + √(γ / μ) / (1 - μ * γ)` before upper-bounding it by `√(9 * γ / μ)`. -/
theorem aciagFuncGap_succ_le_sharp_of_isMinOn {m : ℕ} {μ L γ α : ℝ} {f : Fin m → H → ℝ}
    {θStar : H} (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hmin : IsMinOn (finiteSumObj f) univ θStar) (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (2 * L))
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ)))
    (τ : ℕ → Fin m → ℕ) (θ₀ : H) (k : ℕ) :
    aciagFuncGap f τ γ α θ₀ θStar (k + 1) ≤
      2 * (1 - Real.sqrt (μ * γ)) ^ (k + 1) * aciagFuncGap f τ γ α θ₀ θStar 0 +
        ∑ ℓ ∈ Finset.Icc 0 k,
          (1 - Real.sqrt (μ * γ)) ^ (k - ℓ) *
            (Real.sqrt (2 * γ * aciagFuncGap f τ γ α θ₀ θStar ℓ) *
                ‖aciagGradError f τ γ α θ₀ ℓ‖ +
              (γ + Real.sqrt (γ / μ) / (1 - μ * γ)) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 -
              (μ / 4) * ((1 - μ * γ) / Real.sqrt (μ * γ)) *
                ‖aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ‖ ^ 2) := by
  by_cases hsub : Subsingleton H
  · rw [aciagFuncGap_def, aciagFuncGap_zero, hsub.elim (aciagIter f τ γ α θ₀ (k + 1)) θStar]
    conv_rhs =>
      rw [show finiteSumObj f θ₀ - finiteSumObj f θStar = 0 by
        rw [hsub.elim θ₀ θStar, sub_self]]
    rw [sub_self, mul_zero, zero_add]
    refine Finset.sum_nonneg fun ℓ _ ↦ ?_
    rw [hsub.elim (aciagIter f τ γ α θ₀ ℓ) θStar, hsub.elim (aciagExtrap f τ γ α θ₀ ℓ) θStar,
      hsub.elim (aciagGradError f τ γ α θ₀ ℓ) 0]
    simp
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
    have hLγ : L * γ ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hγ hL.le
      have hrhs : L * (1 / (2 * L)) = 1 / 2 := by field_simp [hL.ne']
      linarith
    have hμγ_half : μ * γ ≤ 1 / 2 := by nlinarith
    have hμγ : μ * γ ≤ 1 := by linarith
    set s : ℝ := Real.sqrt (μ * γ)
    set ρ : ℝ := 1 - s
    have hs_pos : 0 < s := Real.sqrt_pos.2 (mul_pos hμ hγ0)
    have hρ_nn : 0 ≤ ρ := one_sub_sqrt_le_nonneg hμγ
    have hupp := aciagEstMin_sub_le_of_isMinOn (α := α) hμ hconv hsmooth hmin hγ0.le hμγ τ θ₀ k
    have hlow := aciagIter_sub_aciagEstMin_le_sum hμ hL hconv hsmooth hγ0 hγ hα τ θ₀ k
    have hgap_split : aciagFuncGap f τ γ α θ₀ θStar (k + 1) =
        (finiteSumObj f (aciagIter f τ γ α θ₀ (k + 1)) - aciagEstMin f τ γ α θ₀ μ (k + 1)) +
          (aciagEstMin f τ γ α θ₀ μ (k + 1) - finiteSumObj f θStar) := by
      rw [aciagFuncGap_def]
      ring
    have hcomb : aciagFuncGap f τ γ α θ₀ θStar (k + 1) ≤
        2 * ρ ^ (k + 1) * aciagFuncGap f τ γ α θ₀ θStar 0 +
          ∑ ℓ ∈ Finset.Icc 0 k,
            ρ ^ (k - ℓ) *
              (s * ⟪aciagGradError f τ γ α θ₀ ℓ, θStar - aciagExtrap f τ γ α θ₀ ℓ⟫_ℝ +
                ρ * ⟪aciagGradError f τ γ α θ₀ ℓ,
                  aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ⟫_ℝ +
                γ * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 -
                (μ / 2) * ((1 - μ * γ) / s) *
                  ‖aciagExtrap f τ γ α θ₀ ℓ - aciagIter f τ γ α θ₀ ℓ‖ ^ 2) := by
      have hsum_add :
          (∑ ℓ ∈ Finset.Icc 0 k,
              ρ ^ (k - ℓ) *
                (ρ * ⟪aciagGradError f τ γ α θ₀ ℓ,
                    aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ⟫_ℝ +
                  γ * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 -
                  (μ / 2) * ((1 - μ * γ) / s) *
                    ‖aciagExtrap f τ γ α θ₀ ℓ - aciagIter f τ γ α θ₀ ℓ‖ ^ 2)) +
            (∑ ℓ ∈ Finset.Icc 0 k,
              ρ ^ (k - ℓ) * s *
                ⟪aciagGradError f τ γ α θ₀ ℓ, θStar - aciagExtrap f τ γ α θ₀ ℓ⟫_ℝ) =
          ∑ ℓ ∈ Finset.Icc 0 k,
            ρ ^ (k - ℓ) *
              (s * ⟪aciagGradError f τ γ α θ₀ ℓ, θStar - aciagExtrap f τ γ α θ₀ ℓ⟫_ℝ +
                ρ * ⟪aciagGradError f τ γ α θ₀ ℓ,
                  aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ⟫_ℝ +
                γ * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 -
                (μ / 2) * ((1 - μ * γ) / s) *
                  ‖aciagExtrap f τ γ α θ₀ ℓ - aciagIter f τ γ α θ₀ ℓ‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        ring
      dsimp only [ρ, s] at hsum_add ⊢
      linarith [hgap_split, hupp, hlow, hsum_add]
    refine hcomb.trans (add_le_add le_rfl
      (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ_nn _)))
    set eℓ : H := aciagGradError f τ γ α θ₀ ℓ
    set θℓ : H := aciagIter f τ γ α θ₀ ℓ
    set xℓ : H := aciagExtrap f τ γ α θ₀ ℓ
    have hin_split : s * ⟪eℓ, θStar - xℓ⟫_ℝ + ρ * ⟪eℓ, θℓ - xℓ⟫_ℝ =
        s * ⟪eℓ, θStar - θℓ⟫_ℝ + ⟪eℓ, θℓ - xℓ⟫_ℝ := by
      have hvec : θStar - xℓ = (θStar - θℓ) + (θℓ - xℓ) := by abel
      rw [hvec, inner_add_right]
      dsimp only [ρ]
      ring
    have hterm1 : s * ⟪eℓ, θStar - θℓ⟫_ℝ ≤
        Real.sqrt (2 * γ * aciagFuncGap f τ γ α θ₀ θStar ℓ) * ‖eℓ‖ := by
      have hcs : ⟪eℓ, θStar - θℓ⟫_ℝ ≤ ‖θℓ - θStar‖ * ‖eℓ‖ := by
        rw [norm_sub_rev θℓ θStar, mul_comm]
        exact real_inner_le_norm eℓ (θStar - θℓ)
      have hquad : μ / 2 * ‖θℓ - θStar‖ ^ 2 ≤ aciagFuncGap f τ γ α θ₀ θStar ℓ := by
        rw [aciagFuncGap_def]
        exact hconv.half_mul_norm_sub_sq_le_of_isMin hmin θℓ
      have hsq_le : (s * ‖θℓ - θStar‖) ^ 2 ≤ 2 * γ * aciagFuncGap f τ γ α θ₀ θStar ℓ := by
        rw [mul_pow, Real.sq_sqrt (mul_pos hμ hγ0).le]
        have hm := mul_le_mul_of_nonneg_left hquad (by positivity : (0 : ℝ) ≤ 2 * γ)
        linarith
      have hsqrt_le : s * ‖θℓ - θStar‖ ≤ Real.sqrt (2 * γ * aciagFuncGap f τ γ α θ₀ θStar ℓ) :=
        Real.le_sqrt_of_sq_le hsq_le
      calc s * ⟪eℓ, θStar - θℓ⟫_ℝ
          ≤ s * (‖θℓ - θStar‖ * ‖eℓ‖) := mul_le_mul_of_nonneg_left hcs hs_pos.le
        _ = (s * ‖θℓ - θStar‖) * ‖eℓ‖ := by ring
        _ ≤ Real.sqrt (2 * γ * aciagFuncGap f τ γ α θ₀ θStar ℓ) * ‖eℓ‖ :=
            mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg eℓ)
    set c : ℝ := (μ / 2) * ((1 - μ * γ) / s)
    have h1μγ_pos : 0 < 1 - μ * γ := by linarith
    have hc_pos : 0 < c := by positivity
    have hyoung : ⟪eℓ, θℓ - xℓ⟫_ℝ ≤
        (Real.sqrt (γ / μ) / (1 - μ * γ)) * ‖eℓ‖ ^ 2 + (c / 2) * ‖θℓ - xℓ‖ ^ 2 := by
      have hcs : ⟪eℓ, θℓ - xℓ⟫_ℝ ≤ ‖eℓ‖ * ‖θℓ - xℓ‖ := real_inner_le_norm eℓ (θℓ - xℓ)
      have hsq : 0 ≤ (‖eℓ‖ - c * ‖θℓ - xℓ‖) ^ 2 := sq_nonneg _
      have hexp : 2 * c * (‖eℓ‖ * ‖θℓ - xℓ‖) ≤ ‖eℓ‖ ^ 2 + c ^ 2 * ‖θℓ - xℓ‖ ^ 2 := by nlinarith
      have hdiv : ‖eℓ‖ * ‖θℓ - xℓ‖ ≤ (1 / (2 * c)) * ‖eℓ‖ ^ 2 + (c / 2) * ‖θℓ - xℓ‖ ^ 2 := by
        have h2c : 0 < 2 * c := by positivity
        have hm := (le_div_iff₀ h2c).2 (by linarith : (‖eℓ‖ * ‖θℓ - xℓ‖) * (2 * c) ≤
          ‖eℓ‖ ^ 2 + c ^ 2 * ‖θℓ - xℓ‖ ^ 2)
        have hrhs : (‖eℓ‖ ^ 2 + c ^ 2 * ‖θℓ - xℓ‖ ^ 2) / (2 * c) =
            (1 / (2 * c)) * ‖eℓ‖ ^ 2 + (c / 2) * ‖θℓ - xℓ‖ ^ 2 := by
          field_simp [hc_pos.ne']
        rwa [hrhs] at hm
      have hinv : 1 / (2 * c) = Real.sqrt (γ / μ) / (1 - μ * γ) := by
        rw [sqrt_div_eq_sqrt_mul_div hμ hγ0.le]
        dsimp only [c, s]
        field_simp [hμ.ne', hs_pos.ne', h1μγ_pos.ne']
      rw [← hinv]
      exact hcs.trans hdiv
    have hnorm_rev : ‖xℓ - θℓ‖ ^ 2 = ‖θℓ - xℓ‖ ^ 2 := by rw [norm_sub_rev]
    have hc_quarter :
        (c / 2) * ‖θℓ - xℓ‖ ^ 2 - c * ‖θℓ - xℓ‖ ^ 2 =
          -((μ / 4) * ((1 - μ * γ) / s) * ‖θℓ - xℓ‖ ^ 2) := by
      dsimp only [c]
      ring
    change s * ⟪eℓ, θStar - xℓ⟫_ℝ + ρ * ⟪eℓ, θℓ - xℓ⟫_ℝ + γ * ‖eℓ‖ ^ 2 -
          c * ‖xℓ - θℓ‖ ^ 2 ≤
        Real.sqrt (2 * γ * aciagFuncGap f τ γ α θ₀ θStar ℓ) * ‖eℓ‖ +
          (γ + Real.sqrt (γ / μ) / (1 - μ * γ)) * ‖eℓ‖ ^ 2 -
          (μ / 4) * ((1 - μ * γ) / s) * ‖θℓ - xℓ‖ ^ 2
    rw [hin_split, hnorm_rev]
    linarith [hterm1, hyoung, hc_quarter]

/-- Sharp perturbed accelerated-gradient optimality-gap bound for `A-CIAG` relative to the unique
global minimizer `optMinimizer (finiteSumObj f)`, retaining the exact quadratic error coefficient
`γ + √(γ / μ) / (1 - μ * γ)`. -/
theorem aciagFuncGap_succ_le_sharp {m : ℕ} {μ L γ α : ℝ} {f : Fin m → H → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (2 * L))
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ)))
    (τ : ℕ → Fin m → ℕ) (θ₀ : H) (k : ℕ) :
    aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) (k + 1) ≤
      2 * (1 - Real.sqrt (μ * γ)) ^ (k + 1) *
          aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0 +
        ∑ ℓ ∈ Finset.Icc 0 k,
          (1 - Real.sqrt (μ * γ)) ^ (k - ℓ) *
            (Real.sqrt (2 * γ *
                aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) ℓ) *
                ‖aciagGradError f τ γ α θ₀ ℓ‖ +
              (γ + Real.sqrt (γ / μ) / (1 - μ * γ)) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 -
              (μ / 4) * ((1 - μ * γ) / Real.sqrt (μ * γ)) *
                ‖aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ‖ ^ 2) :=
  aciagFuncGap_succ_le_sharp_of_isMinOn hμ hL hconv hsmooth
    (isMinOn_optMinimizer hμ hL hconv hsmooth) hγ0 hγ hα τ θ₀ k

/-- Perturbed accelerated-gradient optimality-gap bound for `A-CIAG` relative to any global
minimizer `θStar` of `finiteSumObj f` when `0 < μ`, `0 < L`, `0 < γ ≤ 1 / (2 * L)`, and
`α = (1 - √(μ γ)) / (1 + √(μ γ))`. -/
theorem aciagFuncGap_succ_le_of_isMinOn {m : ℕ} {μ L γ α : ℝ} {f : Fin m → H → ℝ}
    {θStar : H} (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hmin : IsMinOn (finiteSumObj f) univ θStar) (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (2 * L))
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ)))
    (τ : ℕ → Fin m → ℕ) (θ₀ : H) (k : ℕ) :
    aciagFuncGap f τ γ α θ₀ θStar (k + 1) ≤
      2 * (1 - Real.sqrt (μ * γ)) ^ (k + 1) * aciagFuncGap f τ γ α θ₀ θStar 0 +
        ∑ ℓ ∈ Finset.Icc 0 k,
          (1 - Real.sqrt (μ * γ)) ^ (k - ℓ) *
            (Real.sqrt (2 * γ * aciagFuncGap f τ γ α θ₀ θStar ℓ) *
                ‖aciagGradError f τ γ α θ₀ ℓ‖ +
              Real.sqrt (9 * γ / μ) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 -
              (μ / 4) * ((1 - μ * γ) / Real.sqrt (μ * γ)) *
                ‖aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ‖ ^ 2) := by
  by_cases hsub : Subsingleton H
  · rw [aciagFuncGap_def, aciagFuncGap_zero, hsub.elim (aciagIter f τ γ α θ₀ (k + 1)) θStar]
    conv_rhs =>
      rw [show finiteSumObj f θ₀ - finiteSumObj f θStar = 0 by
        rw [hsub.elim θ₀ θStar, sub_self]]
    rw [sub_self, mul_zero, zero_add]
    refine Finset.sum_nonneg fun ℓ _ ↦ ?_
    rw [hsub.elim (aciagIter f τ γ α θ₀ ℓ) θStar, hsub.elim (aciagExtrap f τ γ α θ₀ ℓ) θStar,
      hsub.elim (aciagGradError f τ γ α θ₀ ℓ) 0]
    simp
  · obtain ⟨_, _, hμγ_half, hμγ⟩ :=
      step_products_le_of_not_subsingleton hsub hL hconv hsmooth hγ0.le hγ
    have h1μγ_pos : 0 < 1 - μ * γ := by linarith
    have hρ_nn : 0 ≤ 1 - Real.sqrt (μ * γ) := one_sub_sqrt_le_nonneg hμγ
    have hcoeff_9 : γ + Real.sqrt (γ / μ) / (1 - μ * γ) ≤ Real.sqrt (9 * γ / μ) := by
      set r : ℝ := Real.sqrt (γ / μ)
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = γ / μ := Real.sq_sqrt (div_nonneg hγ0.le hμ.le)
      have hγ_le_r : γ ≤ r := by
        have hsq : γ ^ 2 ≤ r ^ 2 := by
          rw [hr_sq]
          have h1 : γ ^ 2 = (μ * γ) * (γ / μ) := by field_simp [hμ.ne']
          have h2 : (μ * γ) * (γ / μ) ≤ 1 * (γ / μ) :=
            mul_le_mul_of_nonneg_right hμγ (div_nonneg hγ0.le hμ.le)
          linarith
        exact (sq_le_sq₀ hγ0.le hr_nn).1 hsq
      have hfrac_le : r / (1 - μ * γ) ≤ 2 * r := by
        rw [div_le_iff₀ h1μγ_pos]
        nlinarith
      have h3r : 3 * r = Real.sqrt (9 * γ / μ) := by
        refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).1 ?_
        rw [mul_pow, hr_sq, Real.sq_sqrt (by positivity)]
        ring
      linarith
    have hsharp :=
      aciagFuncGap_succ_le_sharp_of_isMinOn hμ hL hconv hsmooth hmin hγ0 hγ hα τ θ₀ k
    refine hsharp.trans (add_le_add le_rfl (Finset.sum_le_sum fun ℓ _ ↦ ?_))
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ_nn _)
    have hm := mul_le_mul_of_nonneg_right hcoeff_9 (sq_nonneg ‖aciagGradError f τ γ α θ₀ ℓ‖)
    linarith

/-- Perturbed accelerated-gradient optimality-gap bound for `A-CIAG` relative to the unique global
minimizer `optMinimizer (finiteSumObj f)` under `0 < μ`, `0 < L`, `0 < γ ≤ 1 / (2 * L)`, and
`α = (1 - √(μ γ)) / (1 + √(μ γ))`. -/
theorem aciagFuncGap_succ_le {m : ℕ} {μ L γ α : ℝ} {f : Fin m → H → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (2 * L))
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ)))
    (τ : ℕ → Fin m → ℕ) (θ₀ : H) (k : ℕ) :
    aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) (k + 1) ≤
      2 * (1 - Real.sqrt (μ * γ)) ^ (k + 1) *
          aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0 +
        ∑ ℓ ∈ Finset.Icc 0 k,
          (1 - Real.sqrt (μ * γ)) ^ (k - ℓ) *
            (Real.sqrt (2 * γ *
                aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) ℓ) *
                ‖aciagGradError f τ γ α θ₀ ℓ‖ +
              Real.sqrt (9 * γ / μ) * ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 -
              (μ / 4) * ((1 - μ * γ) / Real.sqrt (μ * γ)) *
                ‖aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ‖ ^ 2) :=
  aciagFuncGap_succ_le_of_isMinOn hμ hL hconv hsmooth
    (isMinOn_optMinimizer hμ hL hconv hsmooth) hγ0 hγ hα τ θ₀ k

end EstimationSequence

end Papers.arxiv_1806_00125

end
