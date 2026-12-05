module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Malzer, Hubert Rams, Markus
   Schöberl, "Energy-Based In-Domain Control of a Piezo-Actuated Euler-Bernoulli Beam",
   arXiv:1811.09672v1, https://arxiv.org/abs/1811.09672, DOI:
   https://doi.org/10.1016/j.ifacol.2019.08.025. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_09672.InDomainInterconnection

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Structural (Casimir) Invariants for In-Domain Coupled Port-Hamiltonian Systems

Formalizes Section 4.2 (Eqs. (20)–(22) and Proposition 1 / Eqs. (21a)–(21d)) of Malzer, Rams,
and Schöberl (`arXiv:1811.09672v1`) under standard Lean axioms:

- **Casimir functionals & conditions**: `casimirFunctional` (Eq. (20)),
  `CasimirControllerRowZero` (Eq. (21a)), `CasimirDomainCondition` (Eq. (21b)),
  `CasimirInputObstacle` (Eq. (21c)), `CasimirBoundaryConditionAt` (Eq. (21d)), and the sharp
  combined controller/obstacle condition `CasimirCombinedCondition`.
- **Closed-loop rate & Proposition 1 sufficiency**: `casimirPowerRate` (Eq. (22)),
  `hasDerivAt_casimirFunctional`, `casimir_deriv_eq_zero_of_conditions`, and
  `casimirFunctional_constOn_of_conditions`.
- **Necessity disproofs**: `prop_casimir_conditions_necessity_disproof`
  (showing Eqs. (21a) and (21c) can cancel and fail simultaneously while all standing pH
  assumptions and universal invariance hold; `rc_diag_eq_zero_of_casimirCombinedCondition` shows
  why positive semidefiniteness forces `Rc xc λ λ = 0`) and
  `prop_casimir_conditions_necessity_disproof_spatial` (showing Eq. (21c) can fail pointwise
  while Eqs. (21a), (21b), (21d) and universal invariance hold via mean-zero spatial oscillation).
- **Sharp repaired characterization**: `casimirPowerRate_eq_zero_iff` and
  `casimir_invariant_iff_combined`, proving necessity and sufficiency of `(21b) ∧ (21a+c)`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_1811_09672

/-! ### 1. Casimir functionals and Proposition 1 conditions (Eqs. (20)–(21d)) -/

/-- Casimir functional `C^λ = x_c^λ + ∫ z in a..b, C(jet2Eval q z)` (Eq. (20)). -/
noncomputable def casimirFunctional {n nc : ℕ} (C : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (xc : Fin nc → ℝ) (lam : Fin nc) (a b : ℝ) : ℝ :=
  xc lam + hamiltonianFunctional C q a b

/-- Definitional expansion of `casimirFunctional`. -/
theorem casimirFunctional_def {n nc : ℕ} (C : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (xc : Fin nc → ℝ) (lam : Fin nc) (a b : ℝ) :
    casimirFunctional C q xc lam a b = xc lam + hamiltonianFunctional C q a b := by rfl

/-- Controller row-zero condition `(Jc xc - Rc xc) λ βc = 0` for all `βc` (Eq. (21a)). -/
def CasimirControllerRowZero {nc : ℕ} (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ)
    (xc : Fin nc → ℝ) (lam : Fin nc) : Prop :=
  ∀ βc : Fin nc, (Jc xc - Rc xc) lam βc = 0

/-- Characterization of `CasimirControllerRowZero`. -/
@[simp] theorem casimirControllerRowZero_iff {nc : ℕ}
    (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ) (xc : Fin nc → ℝ) (lam : Fin nc) :
    CasimirControllerRowZero Jc Rc xc lam ↔ ∀ βc : Fin nc, (Jc xc - Rc xc) lam βc = 0 := by rfl

/-- Domain condition `δ_α C^λ (J^{αβ} - R^{αβ}) + Gc_ξ^λ K^{ξη} G_η^β = 0` (Eq. (21b)). -/
def CasimirDomainCondition {m n nc : ℕ} (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (C : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (xc : Fin nc → ℝ) (lam : Fin nc) (z : ℝ) : Prop :=
  ∀ β : Fin n,
    (∑ α : Fin n, variationalDeriv2 C q z α * (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
      ∑ ξ : Fin m, ∑ η : Fin m, Gc xc lam ξ * K ξ η * G (jet4Eval q z) β η = 0

/-- Characterization of `CasimirDomainCondition`. -/
@[simp] theorem casimirDomainCondition_iff {m n nc : ℕ}
    (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ) (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (C : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (xc : Fin nc → ℝ) (lam : Fin nc) (z : ℝ) :
    CasimirDomainCondition J R G Gc K C q xc lam z ↔
      ∀ β : Fin n, (∑ α : Fin n, variationalDeriv2 C q z α *
        (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
        ∑ ξ : Fin m, ∑ η : Fin m, Gc xc lam ξ * K ξ η * G (jet4Eval q z) β η = 0 := by rfl

/-- Input-obstacle condition `δ_α C^λ G_ξ^α K^{ξη} Gc_η^{αc} = 0` at `z` (Eq. (21c)). -/
def CasimirInputObstacle {m n nc : ℕ} (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (C : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (xc : Fin nc → ℝ) (z : ℝ) : Prop :=
  ∀ αc : Fin nc, ∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
    variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc αc η = 0

/-- Characterization of `CasimirInputObstacle`. -/
@[simp] theorem casimirInputObstacle_iff {m n nc : ℕ}
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (C : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (xc : Fin nc → ℝ) (z : ℝ) :
    CasimirInputObstacle G Gc K C q xc z ↔
      ∀ αc : Fin nc, ∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
        variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc αc η = 0 := by rfl

/-- Zero boundary power exchange of the Casimir density `C` on `{a, b}` at time `t`
(Eq. (21d)). -/
def CasimirBoundaryConditionAt {n : ℕ} (C : Jet2Space n → ℝ)
    (x : ℝ → ℝ → Fin n → ℝ) (t a b : ℝ) : Prop :=
  boundaryPower C x t a b = 0

/-- Characterization of `CasimirBoundaryConditionAt`. -/
@[simp] theorem casimirBoundaryConditionAt_iff {n : ℕ} (C : Jet2Space n → ℝ)
    (x : ℝ → ℝ → Fin n → ℝ) (t a b : ℝ) :
    CasimirBoundaryConditionAt C x t a b ↔ boundaryPower C x t a b = 0 := by rfl

/-- Vanishing boundary operators of `C` at `a` and `b` imply `CasimirBoundaryConditionAt`. -/
theorem casimirBoundaryConditionAt_of_boundaryOp_eq_zero {n : ℕ} {C : Jet2Space n → ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {t a b : ℝ}
    (h1a : ∀ α, boundaryOp1 C (x t) a α = 0) (h1b : ∀ α, boundaryOp1 C (x t) b α = 0)
    (h2a : ∀ α, boundaryOp2 C (x t) a α = 0) (h2b : ∀ α, boundaryOp2 C (x t) b α = 0) :
    CasimirBoundaryConditionAt C x t a b := by
  rw [casimirBoundaryConditionAt_iff, boundaryPower_def,
    show boundaryOp1 C (x t) a = 0 from funext h1a,
    show boundaryOp1 C (x t) b = 0 from funext h1b,
    show boundaryOp2 C (x t) a = 0 from funext h2a,
    show boundaryOp2 C (x t) b = 0 from funext h2b]
  simp

/-- Zero-order Casimir densities `C(z, q)` satisfy `CasimirBoundaryConditionAt` automatically. -/
theorem casimirBoundaryConditionAt_of_zeroOrder {n : ℕ} {C : Jet2Space n → ℝ}
    (hC : ∀ z q v w, C (z, q, v, w) = C (z, q, 0, 0))
    (x : ℝ → ℝ → Fin n → ℝ) (t a b : ℝ) :
    CasimirBoundaryConditionAt C x t a b :=
  casimirBoundaryConditionAt_of_boundaryOp_eq_zero
    (fun α ↦ boundaryOp1_eq_zero_of_zeroOrder hC (x t) a α)
    (fun α ↦ boundaryOp1_eq_zero_of_zeroOrder hC (x t) b α)
    (fun α ↦ boundaryOp2_eq_zero_of_zeroOrder hC (x t) a α)
    (fun α ↦ boundaryOp2_eq_zero_of_zeroOrder hC (x t) b α)

/-- Sharp combined condition replacing Eqs. (21a) and (21c): the total coefficient of `∂_{βc} Hc`
in `d/dt C^λ` vanishes on `[a, b]`. -/
noncomputable def CasimirCombinedCondition {m n nc : ℕ}
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (C : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (xc : Fin nc → ℝ) (lam : Fin nc)
    (a b : ℝ) : Prop :=
  ∀ βc : Fin nc, (Jc xc - Rc xc) lam βc - ∫ z in a..b, ∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
    variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc βc η = 0

/-- Characterization of `CasimirCombinedCondition`. -/
@[simp] theorem casimirCombinedCondition_iff {m n nc : ℕ}
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (C : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (xc : Fin nc → ℝ) (lam : Fin nc)
    (a b : ℝ) :
    CasimirCombinedCondition G Jc Rc Gc K C q xc lam a b ↔
      ∀ βc : Fin nc, (Jc xc - Rc xc) lam βc - ∫ z in a..b, ∑ α : Fin n, ∑ ξ : Fin m,
        ∑ η : Fin m, variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc βc η = 0 :=
  by rfl

section CommonParams

variable {m n nc : ℕ} {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ}
  {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
  {Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
  {Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ} {K : Matrix (Fin m) (Fin m) ℝ}
  {C : Jet2Space n → ℝ} {H : Jet2Space n → ℝ} {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)}
  {lam : Fin nc} {a b : ℝ}

/-- Eqs. (21a) and (21c) on `uIcc a b` imply `CasimirCombinedCondition`. -/
theorem casimirCombinedCondition_of_conditions {q : ℝ → Fin n → ℝ} {xc : Fin nc → ℝ}
    (hrow : CasimirControllerRowZero Jc Rc xc lam)
    (hobs : ∀ z ∈ uIcc a b, CasimirInputObstacle G Gc K C q xc z) :
    CasimirCombinedCondition G Jc Rc Gc K C q xc lam a b := by
  intro βc
  have hobs_int : (∫ z in a..b, ∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
      variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc βc η) = 0 :=
    (intervalIntegral.integral_congr fun z hz ↦
      (casimirInputObstacle_iff ..).mp (hobs z hz) βc).trans intervalIntegral.integral_zero
  rw [(casimirControllerRowZero_iff ..).mp hrow βc, hobs_int, sub_zero]

/-- Under standing skew-symmetry and positive semidefiniteness assumptions, `(21b)` and `(21a+c)`
force `Rc xc lam lam = 0` (so `Rc xc` cannot be positive definite). -/
theorem rc_diag_eq_zero_of_casimirCombinedCondition {q : ℝ → Fin n → ℝ} {xc : Fin nc → ℝ}
    (hJ : IsSkewSymmOp J) (hR : IsPosSemidefOp R)
    (hJc : (Jc xc)ᵀ = -(Jc xc)) (hRc : (Rc xc).PosSemidef) (hK : Kᵀ = K) (hab : a ≤ b)
    (hdom : ∀ z ∈ Icc a b, CasimirDomainCondition J R G Gc K C q xc lam z)
    (hcomb : CasimirCombinedCondition G Jc Rc Gc K C q xc lam a b) :
    Rc xc lam lam = 0 := by
  have hdiag : Jc xc lam lam = 0 := by
    have h := congrFun (congrFun hJc lam) lam
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
  have heq : ∀ z ∈ Icc a b, (∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
      variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc lam η) =
      variationalDeriv2 C q z ⬝ᵥ R (jet4Eval q z) *ᵥ variationalDeriv2 C q z := fun z hz ↦ by
    have hsum : (∑ β : Fin n, ((∑ α : Fin n, variationalDeriv2 C q z α *
        (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
        ∑ ξ : Fin m, ∑ η : Fin m, Gc xc lam ξ * K ξ η * G (jet4Eval q z) β η) *
        variationalDeriv2 C q z β) = 0 :=
      Finset.sum_eq_zero fun β _ ↦ by
        rw [(casimirDomainCondition_iff ..).mp (hdom z hz) β, zero_mul]
    have hJ0 : (∑ β : Fin n, ∑ α : Fin n, variationalDeriv2 C q z α *
        J (jet4Eval q z) α β * variationalDeriv2 C q z β) = 0 := by
      have h0 := skewSymmOp_dotProduct_mulVec_eq_zero hJ (jet4Eval q z) (variationalDeriv2 C q z)
      rw [dotProduct] at h0; simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum] at h0
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring).trans h0
    have hR_eq : (∑ β : Fin n, ∑ α : Fin n, variationalDeriv2 C q z α *
        R (jet4Eval q z) α β * variationalDeriv2 C q z β) =
        variationalDeriv2 C q z ⬝ᵥ R (jet4Eval q z) *ᵥ variationalDeriv2 C q z := by
      rw [dotProduct]; simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hG_eq : (∑ β : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
        Gc xc lam ξ * K ξ η * G (jet4Eval q z) β η * variationalDeriv2 C q z β) =
        ∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
          variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc lam η := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
      have hKsym : K η ξ = K ξ η := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hK ξ) η
      rw [hKsym]; ring
    simp_rw [add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, sub_mul,
      Finset.sum_mul] at hsum
    simp_rw [Finset.sum_sub_distrib] at hsum
    rw [hJ0, zero_sub, hR_eq, hG_eq] at hsum; linarith
  have hc0 := (casimirCombinedCondition_iff ..).mp hcomb lam
  simp only [Matrix.sub_apply, hdiag, zero_sub] at hc0
  have hint_nn : 0 ≤ ∫ z in a..b, ∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
      variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc lam η :=
    intervalIntegral.integral_nonneg hab fun z hz ↦ by
      rw [heq z hz]; exact posSemidefOp_dotProduct_mulVec_nonneg hR _ _
  have hrc_nn : 0 ≤ Rc xc lam lam := by
    have hv := hRc.dotProduct_mulVec_nonneg (Pi.single lam (1 : ℝ))
    simpa [star_trivial, dotProduct, Matrix.mulVec_apply_eq_sum, Pi.single_apply] using hv
  linarith

/-! ### 2. Closed-loop Casimir rate formula and Proposition 1 sufficiency -/

/-- Interior closed-loop Casimir rate `d/dt C^λ - boundaryPower C x t₀ a b` (Section 4.2). -/
noncomputable def casimirPowerRate {m n nc : ℕ}
    (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ) (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (C : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (xc0 : Fin nc → ℝ) (H : Jet2Space n → ℝ)
    (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)) (lam : Fin nc) (a b : ℝ) : ℝ :=
  (∑ βc : Fin nc, (Jc xc0 - Rc xc0) lam βc * gradHc xc0 βc) +
    (∫ z in a..b, ∑ β : Fin n, ((∑ α : Fin n, variationalDeriv2 C q z α *
        (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
      ∑ ξ : Fin m, ∑ η : Fin m, Gc xc0 lam ξ * K ξ η * G (jet4Eval q z) β η) *
      variationalDeriv2 H q z β) -
    (∫ z in a..b, ∑ αc : Fin nc, (∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
      variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc0 αc η) * gradHc xc0 αc)

/-- Definitional expansion of `casimirPowerRate`. -/
theorem casimirPowerRate_def {m n nc : ℕ}
    (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ) (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (C : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (xc0 : Fin nc → ℝ) (H : Jet2Space n → ℝ)
    (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)) (lam : Fin nc) (a b : ℝ) :
    casimirPowerRate J R G Jc Rc Gc K C q xc0 H gradHc lam a b =
      (∑ βc : Fin nc, (Jc xc0 - Rc xc0) lam βc * gradHc xc0 βc) +
        (∫ z in a..b, ∑ β : Fin n, ((∑ α : Fin n, variationalDeriv2 C q z α *
            (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
          ∑ ξ : Fin m, ∑ η : Fin m, Gc xc0 lam ξ * K ξ η * G (jet4Eval q z) β η) *
          variationalDeriv2 H q z β) -
        (∫ z in a..b, ∑ αc : Fin nc, (∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
          variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc0 αc η) *
          gradHc xc0 αc) := by rfl

/-- Combine controller row and integrated input-obstacle terms in `casimirPowerRate`. -/
theorem casimirPowerRate_eq_combined
    (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ) (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (C : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (xc0 : Fin nc → ℝ) (H : Jet2Space n → ℝ)
    (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)) (lam : Fin nc) (a b : ℝ)
    (hIntObs : ∀ βc : Fin nc, IntervalIntegrable (fun z ↦ ∑ α : Fin n, ∑ ξ : Fin m,
      ∑ η : Fin m, variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc0 βc η)
      volume a b) :
    casimirPowerRate J R G Jc Rc Gc K C q xc0 H gradHc lam a b =
      (∑ βc : Fin nc, ((Jc xc0 - Rc xc0) lam βc - ∫ z in a..b, ∑ α : Fin n, ∑ ξ : Fin m,
        ∑ η : Fin m, variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc0 βc η) *
          gradHc xc0 βc) +
      (∫ z in a..b, ∑ β : Fin n, ((∑ α : Fin n, variationalDeriv2 C q z α *
          (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
        ∑ ξ : Fin m, ∑ η : Fin m, Gc xc0 lam ξ * K ξ η * G (jet4Eval q z) β η) *
        variationalDeriv2 H q z β) := by
  have hint : ∀ αc ∈ (Finset.univ : Finset (Fin nc)), IntervalIntegrable
      (fun z ↦ (∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
        variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc0 αc η) *
        gradHc xc0 αc) volume a b := fun αc _ ↦ (hIntObs αc).mul_const (gradHc xc0 αc)
  rw [casimirPowerRate_def, intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_mul_const, sub_mul, Finset.sum_sub_distrib]; ring

private lemma integral_dom_eq_zero {q : ℝ → Fin n → ℝ} {xc0 : Fin nc → ℝ}
    (hdom : ∀ z ∈ uIcc a b, CasimirDomainCondition J R G Gc K C q xc0 lam z) :
    (∫ z in a..b, ∑ β : Fin n, ((∑ α : Fin n, variationalDeriv2 C q z α *
        (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
      ∑ ξ : Fin m, ∑ η : Fin m, Gc xc0 lam ξ * K ξ η * G (jet4Eval q z) β η) *
      variationalDeriv2 H q z β) = 0 :=
  (intervalIntegral.integral_congr fun z hz ↦ Finset.sum_eq_zero fun β _ ↦ by
    rw [(casimirDomainCondition_iff ..).mp (hdom z hz) β, zero_mul]).trans
    intervalIntegral.integral_zero

/-- `CasimirDomainCondition` on `uIcc a b` and `CasimirCombinedCondition` imply
`casimirPowerRate = 0`. -/
theorem casimirPowerRate_eq_zero_of_combined {q : ℝ → Fin n → ℝ} {xc0 : Fin nc → ℝ}
    (hdom : ∀ z ∈ uIcc a b, CasimirDomainCondition J R G Gc K C q xc0 lam z)
    (hcomb : CasimirCombinedCondition G Jc Rc Gc K C q xc0 lam a b)
    (hIntObs : ∀ βc : Fin nc, IntervalIntegrable (fun z ↦ ∑ α : Fin n, ∑ ξ : Fin m,
      ∑ η : Fin m, variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc0 βc η)
      volume a b) :
    casimirPowerRate J R G Jc Rc Gc K C q xc0 H gradHc lam a b = 0 := by
  rw [casimirPowerRate_eq_combined J R G Jc Rc Gc K C q xc0 H gradHc lam a b hIntObs,
    Finset.sum_eq_zero fun βc _ ↦ by rw [(casimirCombinedCondition_iff ..).mp hcomb βc, zero_mul],
    integral_dom_eq_zero hdom, add_zero]

/-- Proposition 1 conditions `(21a)`, `(21b)`, `(21c)` imply `casimirPowerRate = 0`. -/
theorem casimirPowerRate_eq_zero_of_conditions {q : ℝ → Fin n → ℝ} {xc0 : Fin nc → ℝ}
    (hrow : CasimirControllerRowZero Jc Rc xc0 lam)
    (hdom : ∀ z ∈ uIcc a b, CasimirDomainCondition J R G Gc K C q xc0 lam z)
    (hobs : ∀ z ∈ uIcc a b, CasimirInputObstacle G Gc K C q xc0 z) :
    casimirPowerRate J R G Jc Rc Gc K C q xc0 H gradHc lam a b = 0 := by
  rw [casimirPowerRate_def,
    Finset.sum_eq_zero fun βc _ ↦ by rw [(casimirControllerRowZero_iff ..).mp hrow βc, zero_mul],
    integral_dom_eq_zero hdom,
    (intervalIntegral.integral_congr fun z hz ↦ Finset.sum_eq_zero fun αc _ ↦ by
      rw [(casimirInputObstacle_iff ..).mp (hobs z hz) αc, zero_mul]).trans
      intervalIntegral.integral_zero,
    add_zero, sub_zero]

private lemma pdePhRhs_dot_variationalDeriv2_expand
    (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ) (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (Gc : Matrix (Fin nc) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) (C H : Jet2Space n → ℝ)
    (q : ℝ → Fin n → ℝ) (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)) (xc0 : Fin nc → ℝ) (z : ℝ) :
    pdePhRhs J R G H q (coupledPlantInput K Gc gradHc xc0) z ⬝ᵥ variationalDeriv2 C q z =
      (∑ β : Fin n, (∑ α : Fin n, variationalDeriv2 C q z α *
          (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) * variationalDeriv2 H q z β) -
        ∑ αc : Fin nc, (∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
          variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc αc η) *
          gradHc xc0 αc := by
  rw [dotProduct]
  simp_rw [pdePhRhs_apply, coupledPlantInput_apply, Dynamics.phOutput_def,
    Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]; congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm).trans Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun αc _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    exact Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun η _ ↦ by ring

/-- Exact time derivative of the Casimir functional `C^λ` along a closed-loop trajectory
(Eq. (22), `eq:Casimir_Conditions_Piezo_C_p`). -/
theorem hasDerivAt_casimirFunctional {x : ℝ → ℝ → Fin n → ℝ} {xc : ℝ → Fin nc → ℝ}
    {I_t I_z : Set ℝ} {t₀ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hC : ContDiff ℝ 3 C)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hIntDom : IntervalIntegrable (fun z ↦ ∑ β : Fin n,
      ((∑ α : Fin n, variationalDeriv2 C (x t₀) z α *
          (J (jet4Eval (x t₀) z) α β - R (jet4Eval (x t₀) z) α β)) +
        ∑ ξ : Fin m, ∑ η : Fin m, Gc (xc t₀) lam ξ * K ξ η * G (jet4Eval (x t₀) z) β η) *
        variationalDeriv2 H (x t₀) z β) volume a b)
    (hIntY : ∀ η : Fin m, IntervalIntegrable (fun z ↦ pdePhOutput G H (x t₀) z η) volume a b)
    (hIntObs : IntervalIntegrable (fun z ↦ ∑ αc : Fin nc, (∑ α : Fin n, ∑ ξ : Fin m,
      ∑ η : Fin m, variationalDeriv2 C (x t₀) z α * G (jet4Eval (x t₀) z) α ξ * K ξ η *
        Gc (xc t₀) αc η) * gradHc (xc t₀) αc) volume a b) :
    HasDerivAt (fun t ↦ casimirFunctional C (x t) (xc t) lam a b)
      (casimirPowerRate J R G Jc Rc Gc K C (x t₀) (xc t₀) H gradHc lam a b +
        boundaryPower C x t₀ a b) t₀ := by
  obtain ⟨hplant, hctrl⟩ := (isClosedLoopTrajectoryOn_iff ..).mp hcl
  have hxc : HasDerivAt (fun t ↦ xc t lam) (Dynamics.phVectorField (Jc (xc t₀)) (Rc (xc t₀))
      (Gc (xc t₀)) gradHc (xc t₀) (coupledControllerInput K G H (x t₀) a b) lam) t₀ :=
    hasDerivAt_pi.mp (hctrl.hasDerivAt ht₀) lam
  have hham := hasDerivAt_hamiltonianFunctional hI_t hI_z ht₀ hab hIcc hC hx
  rw [show (fun t ↦ casimirFunctional C (x t) (xc t) lam a b) =
    fun t ↦ xc t lam + hamiltonianFunctional C (x t) a b from funext fun _ ↦ rfl]
  refine (hxc.add hham).congr_deriv ?_
  let f2 : ℝ → ℝ := fun z ↦ ∑ β : Fin n, (∑ ξ : Fin m, ∑ η : Fin m,
    Gc (xc t₀) lam ξ * K ξ η * G (jet4Eval (x t₀) z) β η) * variationalDeriv2 H (x t₀) z β
  have hf2_eq : f2 = fun z ↦ ∑ ξ : Fin m, ∑ η : Fin m,
      Gc (xc t₀) lam ξ * K ξ η * pdePhOutput G H (x t₀) z η := funext fun z ↦ by
    dsimp [f2]; simp_rw [pdePhOutput_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have hInt2 : IntervalIntegrable f2 volume a b := by
    rw [hf2_eq, show (fun z ↦ ∑ ξ : Fin m, ∑ η : Fin m,
        Gc (xc t₀) lam ξ * K ξ η * pdePhOutput G H (x t₀) z η) =
      ∑ ξ : Fin m, ∑ η : Fin m, fun z ↦
        Gc (xc t₀) lam ξ * K ξ η * pdePhOutput G H (x t₀) z η by ext z; simp]
    exact IntervalIntegrable.sum Finset.univ fun ξ _ ↦
      IntervalIntegrable.sum Finset.univ fun η _ ↦ (hIntY η).const_mul _
  have hInt1 : IntervalIntegrable (fun z ↦ ∑ β : Fin n, (∑ α : Fin n,
      variationalDeriv2 C (x t₀) z α * (J (jet4Eval (x t₀) z) α β - R (jet4Eval (x t₀) z) α β)) *
      variationalDeriv2 H (x t₀) z β) volume a b := by
    rw [show (fun z ↦ ∑ β : Fin n, (∑ α : Fin n, variationalDeriv2 C (x t₀) z α *
          (J (jet4Eval (x t₀) z) α β - R (jet4Eval (x t₀) z) α β)) *
        variationalDeriv2 H (x t₀) z β) = fun z ↦ (∑ β : Fin n,
          ((∑ α : Fin n, variationalDeriv2 C (x t₀) z α *
              (J (jet4Eval (x t₀) z) α β - R (jet4Eval (x t₀) z) α β)) +
            ∑ ξ : Fin m, ∑ η : Fin m, Gc (xc t₀) lam ξ * K ξ η * G (jet4Eval (x t₀) z) β η) *
            variationalDeriv2 H (x t₀) z β) - f2 z from funext fun z ↦ by
      dsimp [f2]; simp_rw [add_mul, Finset.sum_add_distrib]; ring]
    exact hIntDom.sub hInt2
  have hcongr_rhs : (∫ z in a..b, deriv (fun τ ↦ x τ z) t₀ ⬝ᵥ variationalDeriv2 C (x t₀) z) =
      (∫ z in a..b, ∑ β : Fin n, (∑ α : Fin n, variationalDeriv2 C (x t₀) z α *
          (J (jet4Eval (x t₀) z) α β - R (jet4Eval (x t₀) z) α β)) *
        variationalDeriv2 H (x t₀) z β) -
      (∫ z in a..b, ∑ αc : Fin nc, (∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
        variationalDeriv2 C (x t₀) z α * G (jet4Eval (x t₀) z) α ξ * K ξ η *
          Gc (xc t₀) αc η) * gradHc (xc t₀) αc) := by
    rw [← intervalIntegral.integral_sub hInt1 hIntObs]
    exact intervalIntegral.integral_congr fun z hz ↦ by
      rw [hplant.deriv_eq ht₀ (hIcc (by rwa [uIcc_of_le hab] at hz)),
        pdePhRhs_dot_variationalDeriv2_expand]
  have hc_term : (∑ ξ : Fin m, Gc (xc t₀) lam ξ * coupledControllerInput K G H (x t₀) a b ξ) =
      ∫ z in a..b, f2 z := by
    rw [hf2_eq]
    have hint_η : ∀ ξ : Fin m, ∀ η ∈ (Finset.univ : Finset (Fin m)), IntervalIntegrable
        (fun z ↦ Gc (xc t₀) lam ξ * K ξ η * pdePhOutput G H (x t₀) z η) volume a b :=
      fun ξ η _ ↦ (hIntY η).const_mul _
    have hint_ξ : ∀ ξ ∈ (Finset.univ : Finset (Fin m)), IntervalIntegrable (fun z ↦ ∑ η : Fin m,
        Gc (xc t₀) lam ξ * K ξ η * pdePhOutput G H (x t₀) z η) volume a b := fun ξ _ ↦ by
      rw [show (fun z ↦ ∑ η : Fin m, Gc (xc t₀) lam ξ * K ξ η * pdePhOutput G H (x t₀) z η) =
        ∑ η : Fin m, fun z ↦ Gc (xc t₀) lam ξ * K ξ η * pdePhOutput G H (x t₀) z η by ext z; simp]
      exact IntervalIntegrable.sum Finset.univ (hint_η ξ)
    rw [intervalIntegral.integral_finsetSum hint_ξ]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [coupledControllerInput_apply, Finset.mul_sum,
      intervalIntegral.integral_finsetSum (hint_η ξ)]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [integratedPlantOutput_apply, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hph : Dynamics.phVectorField (Jc (xc t₀)) (Rc (xc t₀)) (Gc (xc t₀)) gradHc (xc t₀)
        (coupledControllerInput K G H (x t₀) a b) lam =
      (∑ βc : Fin nc, (Jc (xc t₀) - Rc (xc t₀)) lam βc * gradHc (xc t₀) βc) +
        ∫ z in a..b, f2 z := by
    rw [Dynamics.phVectorField_def, Pi.add_apply, Matrix.mulVec_apply_eq_sum,
      Matrix.mulVec_apply_eq_sum, hc_term]
  have hcomb_int : (∫ z in a..b, f2 z) + (∫ z in a..b, ∑ β : Fin n, (∑ α : Fin n,
        variationalDeriv2 C (x t₀) z α *
          (J (jet4Eval (x t₀) z) α β - R (jet4Eval (x t₀) z) α β)) *
        variationalDeriv2 H (x t₀) z β) =
      ∫ z in a..b, ∑ β : Fin n, ((∑ α : Fin n, variationalDeriv2 C (x t₀) z α *
          (J (jet4Eval (x t₀) z) α β - R (jet4Eval (x t₀) z) α β)) +
        ∑ ξ : Fin m, ∑ η : Fin m, Gc (xc t₀) lam ξ * K ξ η * G (jet4Eval (x t₀) z) β η) *
        variationalDeriv2 H (x t₀) z β := by
    rw [← intervalIntegral.integral_add hInt2 hInt1]
    exact intervalIntegral.integral_congr fun z _ ↦ by
      dsimp [f2]; simp_rw [add_mul, Finset.sum_add_distrib]; ring
  rw [hph, hcongr_rhs, ← boundaryPower_def, casimirPowerRate_def]; linarith [hcomb_int]

private lemma continuousOn_variationalDeriv2_uIcc {n : ℕ} {H : Jet2Space n → ℝ}
    {q : ℝ → Fin n → ℝ} {I_z : Set ℝ} {a b : ℝ} (hI_z : IsOpen I_z) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H) (hq : ContDiffOn ℝ 4 q I_z) :
    ContinuousOn (fun z ↦ variationalDeriv2 H q z) (uIcc a b) := by
  rw [uIcc_of_le hab]; exact (continuousOn_variationalDeriv2 hI_z hH hq).mono hIcc

private lemma continuousOn_matrix_entry {p q : ℕ} {s : Set ℝ}
    {A : ℝ → Matrix (Fin p) (Fin q) ℝ} (hA : ContinuousOn A s) (i : Fin p) (j : Fin q) :
    ContinuousOn (fun z ↦ A z i j) s :=
  (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hA)

/-- Continuity-based corollary of `hasDerivAt_casimirFunctional`. -/
theorem hasDerivAt_casimirFunctional_of_continuousOn {x : ℝ → ℝ → Fin n → ℝ} {xc : ℝ → Fin nc → ℝ}
    {I_t I_z : Set ℝ} {t₀ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hC : ContDiff ℝ 3 C) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hJ_cont : ContinuousOn (fun z ↦ J (jet4Eval (x t₀) z)) (Icc a b))
    (hR_cont : ContinuousOn (fun z ↦ R (jet4Eval (x t₀) z)) (Icc a b))
    (hG_cont : ContinuousOn (fun z ↦ G (jet4Eval (x t₀) z)) (Icc a b)) :
    HasDerivAt (fun t ↦ casimirFunctional C (x t) (xc t) lam a b)
      (casimirPowerRate J R G Jc Rc Gc K C (x t₀) (xc t₀) H gradHc lam a b +
        boundaryPower C x t₀ a b) t₀ := by
  have hx_t0 : ContDiffOn ℝ 4 (x t₀) I_z :=
    hx.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz ↦ ⟨ht₀, hz⟩
  have hvC := continuousOn_variationalDeriv2_uIcc hI_z hab hIcc hC hx_t0
  have hvH := continuousOn_variationalDeriv2_uIcc hI_z hab hIcc hH hx_t0
  rw [← uIcc_of_le hab] at hJ_cont hR_cont hG_cont
  refine hasDerivAt_casimirFunctional hI_t hI_z ht₀ hab hIcc hC hx hcl ?_ ?_ ?_
  · exact ContinuousOn.intervalIntegrable <| continuousOn_finsetSum Finset.univ fun β _ ↦
      (ContinuousOn.add (continuousOn_finsetSum Finset.univ fun α _ ↦
        ((continuous_apply α).comp_continuousOn hvC).mul
          ((continuousOn_matrix_entry hJ_cont α β).sub (continuousOn_matrix_entry hR_cont α β)))
        (continuousOn_finsetSum Finset.univ fun ξ _ ↦ continuousOn_finsetSum Finset.univ fun η _ ↦
          continuousOn_const.mul (continuousOn_matrix_entry hG_cont β η))).mul
        ((continuous_apply β).comp_continuousOn hvH)
  · intro η; refine ContinuousOn.intervalIntegrable ?_; simp_rw [pdePhOutput_apply]
    exact continuousOn_finsetSum Finset.univ fun β _ ↦
      (continuousOn_matrix_entry hG_cont β η).mul ((continuous_apply β).comp_continuousOn hvH)
  · exact ContinuousOn.intervalIntegrable <| continuousOn_finsetSum Finset.univ fun αc _ ↦
      (continuousOn_finsetSum Finset.univ fun α _ ↦ continuousOn_finsetSum Finset.univ fun ξ _ ↦
        continuousOn_finsetSum Finset.univ fun η _ ↦
          ((((continuous_apply α).comp_continuousOn hvC).mul
            (continuousOn_matrix_entry hG_cont α ξ)).mul continuousOn_const).mul
            continuousOn_const).mul continuousOn_const

/-- Along a closed-loop trajectory satisfying `CasimirBoundaryConditionAt`, `HasDerivAt ... 0 t₀`
is equivalent to `casimirPowerRate = 0`. -/
theorem hasDerivAt_casimirFunctional_eq_zero_iff_rate {x : ℝ → ℝ → Fin n → ℝ}
    {xc : ℝ → Fin nc → ℝ} {I_t I_z : Set ℝ} {t₀ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hC : ContDiff ℝ 3 C)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hbd : CasimirBoundaryConditionAt C x t₀ a b)
    (hIntDom : IntervalIntegrable (fun z ↦ ∑ β : Fin n,
      ((∑ α : Fin n, variationalDeriv2 C (x t₀) z α *
          (J (jet4Eval (x t₀) z) α β - R (jet4Eval (x t₀) z) α β)) +
        ∑ ξ : Fin m, ∑ η : Fin m, Gc (xc t₀) lam ξ * K ξ η * G (jet4Eval (x t₀) z) β η) *
        variationalDeriv2 H (x t₀) z β) volume a b)
    (hIntY : ∀ η : Fin m, IntervalIntegrable (fun z ↦ pdePhOutput G H (x t₀) z η) volume a b)
    (hIntObs : IntervalIntegrable (fun z ↦ ∑ αc : Fin nc, (∑ α : Fin n, ∑ ξ : Fin m,
      ∑ η : Fin m, variationalDeriv2 C (x t₀) z α * G (jet4Eval (x t₀) z) α ξ * K ξ η *
        Gc (xc t₀) αc η) * gradHc (xc t₀) αc) volume a b) :
    HasDerivAt (fun t ↦ casimirFunctional C (x t) (xc t) lam a b) 0 t₀ ↔
      casimirPowerRate J R G Jc Rc Gc K C (x t₀) (xc t₀) H gradHc lam a b = 0 := by
  have hd := hasDerivAt_casimirFunctional hI_t hI_z ht₀ hab hIcc hC hx hcl hIntDom hIntY hIntObs
  rw [(casimirBoundaryConditionAt_iff ..).mp hbd, add_zero] at hd
  exact ⟨fun h0 ↦ hd.unique h0, fun hz ↦ by rwa [hz] at hd⟩

private lemma intervalIntegrable_zero_of_eqOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ z ∈ uIcc a b, f z = 0) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := (0 : ℝ))).congr
    fun z hz ↦ (hf z (Set.uIoc_subset_uIcc hz)).symm

/-- Repaired sufficiency theorem: Eqs. (21b), `(21a+c)` (`CasimirCombinedCondition`), and (21d)
imply `HasDerivAt (casimirFunctional) 0 t₀`. -/
theorem casimir_deriv_eq_zero_of_combined {x : ℝ → ℝ → Fin n → ℝ} {xc : ℝ → Fin nc → ℝ}
    {I_t I_z : Set ℝ} {t₀ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hC : ContDiff ℝ 3 C)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hdom : ∀ z ∈ Icc a b, CasimirDomainCondition J R G Gc K C (x t₀) (xc t₀) lam z)
    (hcomb : CasimirCombinedCondition G Jc Rc Gc K C (x t₀) (xc t₀) lam a b)
    (hbd : CasimirBoundaryConditionAt C x t₀ a b)
    (hIntY : ∀ η : Fin m, IntervalIntegrable (fun z ↦ pdePhOutput G H (x t₀) z η) volume a b)
    (hIntObs : ∀ βc : Fin nc, IntervalIntegrable (fun z ↦ ∑ α : Fin n, ∑ ξ : Fin m,
      ∑ η : Fin m, variationalDeriv2 C (x t₀) z α * G (jet4Eval (x t₀) z) α ξ * K ξ η *
        Gc (xc t₀) βc η) volume a b) :
    HasDerivAt (fun t ↦ casimirFunctional C (x t) (xc t) lam a b) 0 t₀ := by
  have hdom_u : ∀ z ∈ uIcc a b, CasimirDomainCondition J R G Gc K C (x t₀) (xc t₀) lam z := by
    rwa [uIcc_of_le hab]
  have hIntDom : IntervalIntegrable (fun z ↦ ∑ β : Fin n,
      ((∑ α : Fin n, variationalDeriv2 C (x t₀) z α *
          (J (jet4Eval (x t₀) z) α β - R (jet4Eval (x t₀) z) α β)) +
        ∑ ξ : Fin m, ∑ η : Fin m, Gc (xc t₀) lam ξ * K ξ η * G (jet4Eval (x t₀) z) β η) *
        variationalDeriv2 H (x t₀) z β) volume a b :=
    intervalIntegrable_zero_of_eqOn fun z hz ↦ Finset.sum_eq_zero fun β _ ↦ by
      rw [(casimirDomainCondition_iff ..).mp (hdom_u z hz) β, zero_mul]
  have hIntObsSum : IntervalIntegrable (fun z ↦ ∑ αc : Fin nc, (∑ α : Fin n, ∑ ξ : Fin m,
      ∑ η : Fin m, variationalDeriv2 C (x t₀) z α * G (jet4Eval (x t₀) z) α ξ * K ξ η *
        Gc (xc t₀) αc η) * gradHc (xc t₀) αc) volume a b := by
    rw [show (fun z ↦ ∑ αc : Fin nc, (∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
        variationalDeriv2 C (x t₀) z α * G (jet4Eval (x t₀) z) α ξ * K ξ η *
          Gc (xc t₀) αc η) * gradHc (xc t₀) αc) =
      ∑ αc : Fin nc, fun z ↦ (∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
        variationalDeriv2 C (x t₀) z α * G (jet4Eval (x t₀) z) α ξ * K ξ η *
          Gc (xc t₀) αc η) * gradHc (xc t₀) αc by ext z; simp]
    exact IntervalIntegrable.sum Finset.univ fun αc _ ↦ (hIntObs αc).mul_const _
  have hd := hasDerivAt_casimirFunctional hI_t hI_z ht₀ hab hIcc hC hx hcl hIntDom hIntY
    hIntObsSum
  rwa [casimirPowerRate_eq_zero_of_combined hdom_u hcomb hIntObs,
    (casimirBoundaryConditionAt_iff ..).mp hbd, add_zero] at hd

/-- Proposition 1 (`⇐`): Eqs. (21a)–(21d) imply `HasDerivAt (casimirFunctional) 0 t₀`. -/
theorem casimir_deriv_eq_zero_of_conditions {x : ℝ → ℝ → Fin n → ℝ} {xc : ℝ → Fin nc → ℝ}
    {I_t I_z : Set ℝ} {t₀ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hC : ContDiff ℝ 3 C)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hrow : CasimirControllerRowZero Jc Rc (xc t₀) lam)
    (hdom : ∀ z ∈ Icc a b, CasimirDomainCondition J R G Gc K C (x t₀) (xc t₀) lam z)
    (hobs : ∀ z ∈ Icc a b, CasimirInputObstacle G Gc K C (x t₀) (xc t₀) z)
    (hbd : CasimirBoundaryConditionAt C x t₀ a b)
    (hIntY : ∀ η : Fin m, IntervalIntegrable (fun z ↦ pdePhOutput G H (x t₀) z η) volume a b) :
    HasDerivAt (fun t ↦ casimirFunctional C (x t) (xc t) lam a b) 0 t₀ := by
  have hobs_u : ∀ z ∈ uIcc a b, CasimirInputObstacle G Gc K C (x t₀) (xc t₀) z := by
    rwa [uIcc_of_le hab]
  exact casimir_deriv_eq_zero_of_combined hI_t hI_z ht₀ hab hIcc hC hx hcl hdom
    (casimirCombinedCondition_of_conditions hrow hobs_u) hbd hIntY
    fun βc ↦ intervalIntegrable_zero_of_eqOn fun z hz ↦ (casimirInputObstacle_iff ..).mp
      (hobs_u z hz) βc

private lemma eq_of_hasDerivAt_zero_on_Icc {f : ℝ → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hd : ∀ t ∈ Icc t₁ t₂, HasDerivAt f 0 t) : f t₂ = f t₁ := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hlt
      (fun t ht' ↦ (hd t ht').continuousAt.continuousWithinAt)
      (fun t ht' ↦ hd t (Ioo_subset_Icc_self ht'))
    rcases div_eq_zero_iff.mp hslope.symm with hsub | h0
    · exact sub_eq_zero.mp hsub
    · exact absurd h0 (sub_ne_zero.mpr hlt.ne')

/-- Constancy of `casimirFunctional` along `[t₁, t₂] ⊆ I_t` under Eqs. (21a)–(21d). -/
theorem casimirFunctional_constOn_of_conditions {x : ℝ → ℝ → Fin n → ℝ} {xc : ℝ → Fin nc → ℝ}
    {I_t I_z : Set ℝ} {t₁ t₂ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht_sub : Icc t₁ t₂ ⊆ I_t)
    (ht₁₂ : t₁ ≤ t₂) (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z) (hC : ContDiff ℝ 3 C)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hrow : ∀ t ∈ Icc t₁ t₂, CasimirControllerRowZero Jc Rc (xc t) lam)
    (hdom : ∀ t ∈ Icc t₁ t₂, ∀ z ∈ Icc a b,
      CasimirDomainCondition J R G Gc K C (x t) (xc t) lam z)
    (hobs : ∀ t ∈ Icc t₁ t₂, ∀ z ∈ Icc a b, CasimirInputObstacle G Gc K C (x t) (xc t) z)
    (hbd : ∀ t ∈ Icc t₁ t₂, CasimirBoundaryConditionAt C x t a b)
    (hIntY : ∀ t ∈ Icc t₁ t₂, ∀ η : Fin m,
      IntervalIntegrable (fun z ↦ pdePhOutput G H (x t) z η) volume a b) :
    casimirFunctional C (x t₂) (xc t₂) lam a b = casimirFunctional C (x t₁) (xc t₁) lam a b :=
  eq_of_hasDerivAt_zero_on_Icc ht₁₂ fun t ht ↦
    casimir_deriv_eq_zero_of_conditions hI_t hI_z (ht_sub ht) hab hIcc hC hx hcl
      (hrow t ht) (hdom t ht) (hobs t ht) (hbd t ht) (hIntY t ht)

/-- Constancy of `casimirFunctional` along `[t₁, t₂] ⊆ I_t` under `(21b)`, `(21a+c)`, `(21d)`. -/
theorem casimirFunctional_constOn_of_combined {x : ℝ → ℝ → Fin n → ℝ} {xc : ℝ → Fin nc → ℝ}
    {I_t I_z : Set ℝ} {t₁ t₂ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht_sub : Icc t₁ t₂ ⊆ I_t)
    (ht₁₂ : t₁ ≤ t₂) (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z) (hC : ContDiff ℝ 3 C)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hdom : ∀ t ∈ Icc t₁ t₂, ∀ z ∈ Icc a b,
      CasimirDomainCondition J R G Gc K C (x t) (xc t) lam z)
    (hcomb : ∀ t ∈ Icc t₁ t₂, CasimirCombinedCondition G Jc Rc Gc K C (x t) (xc t) lam a b)
    (hbd : ∀ t ∈ Icc t₁ t₂, CasimirBoundaryConditionAt C x t a b)
    (hIntY : ∀ t ∈ Icc t₁ t₂, ∀ η : Fin m,
      IntervalIntegrable (fun z ↦ pdePhOutput G H (x t) z η) volume a b)
    (hIntObs : ∀ t ∈ Icc t₁ t₂, ∀ βc : Fin nc, IntervalIntegrable
      (fun z ↦ ∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
        variationalDeriv2 C (x t) z α * G (jet4Eval (x t) z) α ξ * K ξ η *
          Gc (xc t) βc η) volume a b) :
    casimirFunctional C (x t₂) (xc t₂) lam a b = casimirFunctional C (x t₁) (xc t₁) lam a b :=
  eq_of_hasDerivAt_zero_on_Icc ht₁₂ fun t ht ↦
    casimir_deriv_eq_zero_of_combined hI_t hI_z (ht_sub ht) hab hIcc hC hx hcl
      (hdom t ht) (hcomb t ht) (hbd t ht) (hIntY t ht) (hIntObs t ht)

end CommonParams

/-! ### 3. Disproofs of Proposition 1's necessity direction -/

private lemma zeroOrder_proj_variationalDeriv2 {n : ℕ} (φ : ℝ → ℝ) (β : Fin n)
    (q : ℝ → Fin n → ℝ) (w : ℝ) (γ : Fin n) :
    variationalDeriv2 (fun p : Jet2Space n ↦ φ p.1 * p.2.1 β) q w γ =
      if β = γ then φ w else 0 := by
  rw [variationalDeriv2_zeroOrder (fun z v ↦ φ z * v β), partialVal_def, jet2Eval_fst]
  have hf := ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ)
    β).hasFDerivAt (x := (jet2Eval q w).2.1)).const_mul (φ w)
  have hfun : (fun v : Fin n → ℝ ↦ φ w * v β) =
      fun v ↦ φ w * (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) β) v := rfl
  change fderiv ℝ (fun v : Fin n → ℝ ↦ φ w * v β) (jet2Eval q w).2.1 (Pi.single γ 1) = _
  rw [hfun, hf.fderiv]
  by_cases h : β = γ
  · subst h; simp
  · simp [h]

/-- Counterexample 1 disproving Proposition 1's necessity (`⇒`) direction: on `[0, 1]` with
`n = 1, m = 1, nc = 2, λ = 0`, `J = 0, R = 0, G = 1, K = 1`, `Jc = !![0, 1; -1, 0]`,
`Rc = !![0, 0; 0, 3]` (positive semidefinite, as `rc_diag_eq_zero_of_casimirCombinedCondition`
precludes `Rc xc 0 0 > 0`), `Gc = !![0; 1]`, and `C(p) = p.2.1 0`, all standing pH assumptions
hold and `d/dt C^0 = 0` for every `(H, Hc)` and closed-loop trajectory, yet BOTH Eq. (21a) and
Eq. (21c) fail everywhere. -/
theorem prop_casimir_conditions_necessity_disproof :
    let J : Jet4Space 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let R : Jet4Space 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let G : Jet4Space 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Jc : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 1; -1, 0]
    let Rc : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 0; 0, 3]
    let Gc : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ !![0; 1]
    let C : Jet2Space 1 → ℝ := fun p ↦ p.2.1 0
    IsSkewSymmOp J ∧ IsPosSemidefOp R ∧ (∀ xc, (Jc xc)ᵀ = -(Jc xc)) ∧
    (∀ xc, (Rc xc).PosSemidef) ∧ Kᵀ = K ∧ ContDiff ℝ ∞ C ∧
    (∀ q xc0 z, CasimirDomainCondition J R G Gc K C q xc0 0 z) ∧
    (∀ x t, CasimirBoundaryConditionAt C x t 0 1) ∧
    (∀ (H : Jet2Space 1 → ℝ) (Hc : (Fin 2 → ℝ) → ℝ) (gradHc : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (I_t I_z : Set ℝ) (t₀ : ℝ) (x : ℝ → ℝ → Fin 1 → ℝ) (xc : ℝ → Fin 2 → ℝ),
      ContDiff ℝ 3 H → (∀ y, HasFDerivAt Hc (Dynamics.dotProductCLM (gradHc y)) y) →
      IsOpen I_t → IsOpen I_z → t₀ ∈ I_t → Icc 0 1 ⊆ I_z →
      ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z) →
      IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc 0 1 I_t I_z →
      HasDerivAt (fun t ↦ casimirFunctional C (x t) (xc t) 0 0 1) 0 t₀) ∧
    (∀ xc0, ¬ CasimirControllerRowZero Jc Rc xc0 0) ∧
    (∀ q xc0 z, ¬ CasimirInputObstacle G Gc K C q xc0 z) := by
  intro J R G K Jc Rc Gc C
  have hC_smooth : ContDiff ℝ ∞ C :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  have hC_var : ∀ q z, variationalDeriv2 C q z 0 = 1 := fun q z ↦ by
    simpa [C] using zeroOrder_proj_variationalDeriv2 (fun _ ↦ 1) (0 : Fin 1) q z 0
  have hJc : ∀ xc, (Jc xc)ᵀ = -(Jc xc) := fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Jc]
  have hRc : ∀ xc, (Rc xc).PosSemidef := fun _ ↦
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Rc]) fun v ↦ by
        simp only [star_trivial, dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Rc,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
          zero_add]
        nlinarith [sq_nonneg (v 1)]
  have hdom : ∀ q xc0 z, CasimirDomainCondition J R G Gc K C q xc0 0 z := fun q xc0 z β ↦ by
    fin_cases β; simp [J, R, G, K, Gc]
  have hbd : ∀ x t, CasimirBoundaryConditionAt C x t 0 1 := fun x t ↦
    casimirBoundaryConditionAt_of_zeroOrder (fun _ _ _ _ ↦ rfl) x t 0 1
  have hcomb : ∀ q xc0, CasimirCombinedCondition G Jc Rc Gc K C q xc0 0 0 1 := fun q xc0 βc ↦ by
    fin_cases βc <;> simp [Jc, Rc, G, K, Gc, hC_var]
  refine ⟨(isSkewSymmOp_iff _).mpr fun _ ↦ by simp [J],
    (isPosSemidefOp_iff _).mpr fun _ ↦ Matrix.PosSemidef.zero,
    hJc, hRc, transpose_one, hC_smooth, hdom, hbd, ?_,
    fun xc0 h ↦ by have h1 := (casimirControllerRowZero_iff ..).mp h 1; simp [Jc, Rc] at h1,
    fun q xc0 z h ↦ by
      have h1 := (casimirInputObstacle_iff ..).mp h 1; simp [G, K, Gc, hC_var] at h1⟩
  intro H Hc gradHc I_t I_z t₀ x xc hH _ hI_t hI_z ht₀ hIcc hx hcl
  have hx_t0 : ContDiffOn ℝ 4 (x t₀) I_z :=
    hx.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz ↦ ⟨ht₀, hz⟩
  have hvH := continuousOn_variationalDeriv2_uIcc hI_z zero_le_one hIcc hH hx_t0
  have hIntY : ∀ η : Fin 1, IntervalIntegrable (fun z ↦ pdePhOutput G H (x t₀) z η) volume 0 1 :=
    fun η ↦ ContinuousOn.intervalIntegrable <| by
      simp_rw [pdePhOutput_apply, G]
      exact continuousOn_finsetSum Finset.univ fun β _ ↦
        continuousOn_const.mul ((continuous_apply β).comp_continuousOn hvH)
  exact casimir_deriv_eq_zero_of_combined hI_t hI_z ht₀ zero_le_one hIcc
    (hC_smooth.of_le (by norm_num)) hx hcl (fun z _ ↦ hdom (x t₀) (xc t₀) z)
    (hcomb (x t₀) (xc t₀)) (hbd x t₀) hIntY fun βc ↦ by simp [G, K, Gc, hC_var]

/-- Concrete closed-loop trajectory witness inhabiting Counterexample 1 with quadratic
Hamiltonians `H(p) = ½ q₀²` and `Hc(y) = ½ (y₀² + y₁²)`. -/
theorem prop_casimir_conditions_necessity_witness (t₀ : ℝ) :
    let J : Jet4Space 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let R : Jet4Space 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let G : Jet4Space 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Jc : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 1; -1, 0]
    let Rc : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 0; 0, 3]
    let Gc : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ !![0; 1]
    let C : Jet2Space 1 → ℝ := fun p ↦ p.2.1 0
    let H : Jet2Space 1 → ℝ := fun p ↦ (1 / 2 : ℝ) * (p.2.1 0) ^ 2
    let Hc : (Fin 2 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y)
    let gradHc : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
    let x : ℝ → ℝ → Fin 1 → ℝ := fun t _ _ ↦ -Real.exp (-t)
    let xc : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp (-t), -Real.exp (-t)]
    IsFinitePhController Jc Rc Hc gradHc ∧ ContDiff ℝ 3 H ∧
    ContDiff ℝ 4 (Function.uncurry x) ∧
    IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc 0 1 univ univ ∧
    (∀ t, casimirFunctional C (x t) (xc t) 0 0 1 = 0) ∧
    HasDerivAt (fun t ↦ casimirFunctional C (x t) (xc t) 0 0 1) 0 t₀ := by
  intro J R G K Jc Rc Gc C H Hc gradHc x xc
  have hce := prop_casimir_conditions_necessity_disproof
  have hCtrl : IsFinitePhController Jc Rc Hc gradHc :=
    (isFinitePhController_iff ..).mpr ⟨hce.2.2.1, hce.2.2.2.1, fun y ↦ by
      convert Dynamics.hasFDerivAt_quadraticForm (Q := (1 : Matrix (Fin 2) (Fin 2) ℝ))
        transpose_one y using 2
      simp [gradHc]⟩
  have hH_cd : ContDiff ℝ 3 H := contDiff_const.mul
    (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).contDiff.comp
      (contDiff_fst.comp contDiff_snd)).pow 2)
  have hx_cd : ContDiff ℝ 4 (Function.uncurry x) :=
    contDiff_pi.mpr fun _ ↦ (Real.contDiff_exp.comp contDiff_fst.neg).neg
  have hH_var : ∀ q z, variationalDeriv2 H q z 0 = q z 0 := fun q z ↦ by
    rw [variationalDeriv2_zeroOrder (fun _ v ↦ (1 / 2 : ℝ) * (v 0) ^ 2), partialVal_def,
      jet2Eval_snd_fst]
    have hp := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ)
      0).hasFDerivAt (x := q z)
    have hf := (hp.pow 2).const_mul (1 / 2 : ℝ)
    have hfun : (fun v : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (v 0) ^ 2) = fun v ↦
        (1 / 2 : ℝ) * (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0 v) ^ 2 :=
      rfl
    change fderiv ℝ (fun v : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (v 0) ^ 2) (q z) (Pi.single 0 1) = _
    rw [hfun, hf.fderiv]; simp
  have hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc 0 1 univ univ := by
    refine (isClosedLoopTrajectoryOn_iff ..).mpr ⟨?_, ?_⟩
    · refine (isPdePhTrajectoryOn_iff ..).mpr fun t _ z _ ↦ ?_
      have hd : HasDerivAt (fun τ ↦ x τ z) (fun _ ↦ Real.exp (-t)) t := by
        rw [hasDerivAt_pi]; intro _
        have hexp := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).neg
        refine hexp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
        ring
      refine hd.congr_deriv ?_
      ext α; fin_cases α
      simp [pdePhRhs_apply, coupledPlantInput_apply, Dynamics.phOutput_def,
        Matrix.mulVec_apply_eq_sum, J, R, G, K, Gc, gradHc, xc]
    · refine (isControllerTrajectoryOn_iff ..).mpr fun t _ ↦ ?_
      have hd : HasDerivAt xc ![-Real.exp (-t), Real.exp (-t)] t := by
        rw [hasDerivAt_pi]; intro i
        have h1 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
        fin_cases i
        · exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
            (by simp)
        · exact (h1.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
            (by simp)
      refine hd.congr_deriv ?_
      have hout : coupledControllerInput K G H (x t) 0 1 = fun _ ↦ -Real.exp (-t) := by
        ext ξ; fin_cases ξ
        simp [coupledControllerInput_apply, integratedPlantOutput_apply, pdePhOutput_apply,
          K, G, hH_var, x]
      ext i; fin_cases i
      · simp [Dynamics.phVectorField_def, Jc, Rc, Gc, gradHc, xc]
      · simp [Dynamics.phVectorField_def, Jc, Rc, Gc, gradHc, xc, hout]
        ring
  have hzero : ∀ t, casimirFunctional C (x t) (xc t) 0 0 1 = 0 := fun t ↦ by
    rw [casimirFunctional_def, hamiltonianFunctional_def]; simp [C, x, xc]
  exact ⟨hCtrl, hH_cd, hx_cd, hcl, hzero, funext hzero ▸ hasDerivAt_const t₀ 0⟩

/-- Counterexample 2 disproving Proposition 1's necessity (`⇒`) direction via spatial oscillation:
on `[0, 1]` with `n = 2, m = 2, nc = 2, λ = 0`, `J = !![0, 1; -1, 0]`, `R = 0`, `Jc = 0`,
`Rc = 0`, `K = 1`, `Gc = !![0, 1; 1, 0]`, `G(p) = !![cos(2π z), 0; 0, -1]`, and
`C(p) = p.2.1 0`, Eqs. (21a), (21b), (21d) and universal Casimir invariance hold, yet Eq. (21c)
fails pointwise at `z = 0`. -/
theorem prop_casimir_conditions_necessity_disproof_spatial :
    let J : Jet4Space 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 1; -1, 0]
    let R : Jet4Space 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let Jc : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let Rc : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Gc : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 1; 1, 0]
    let G : Jet4Space 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun p ↦ !![Real.cos (2 * Real.pi * p.1), 0; 0, -1]
    let C : Jet2Space 2 → ℝ := fun p ↦ p.2.1 0
    IsSkewSymmOp J ∧ IsPosSemidefOp R ∧ (∀ xc, (Jc xc)ᵀ = -(Jc xc)) ∧
    (∀ xc, (Rc xc).PosSemidef) ∧ Kᵀ = K ∧ ContDiff ℝ ∞ C ∧
    (∀ xc0, CasimirControllerRowZero Jc Rc xc0 0) ∧
    (∀ q xc0 z, CasimirDomainCondition J R G Gc K C q xc0 0 z) ∧
    (∀ x t, CasimirBoundaryConditionAt C x t 0 1) ∧
    (∀ (H : Jet2Space 2 → ℝ) (Hc : (Fin 2 → ℝ) → ℝ) (gradHc : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (I_t I_z : Set ℝ) (t₀ : ℝ) (x : ℝ → ℝ → Fin 2 → ℝ) (xc : ℝ → Fin 2 → ℝ),
      ContDiff ℝ 3 H → (∀ y, HasFDerivAt Hc (Dynamics.dotProductCLM (gradHc y)) y) →
      IsOpen I_t → IsOpen I_z → t₀ ∈ I_t → Icc 0 1 ⊆ I_z →
      ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z) →
      IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc 0 1 I_t I_z →
      HasDerivAt (fun t ↦ casimirFunctional C (x t) (xc t) 0 0 1) 0 t₀) ∧
    (∀ q xc0, ¬ CasimirInputObstacle G Gc K C q xc0 0) := by
  intro J R Jc Rc K Gc G C
  have hC_smooth : ContDiff ℝ ∞ C :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  have hC_var : ∀ q z, variationalDeriv2 C q z = ![1, 0] := fun q z ↦ by
    ext α
    have h := zeroOrder_proj_variationalDeriv2 (fun _ : ℝ ↦ 1) (0 : Fin 2) q z α
    rw [show (fun p : Jet2Space 2 ↦ (1 : ℝ) * p.2.1 0) = C from
      funext fun _ ↦ one_mul _] at h
    fin_cases α <;> simpa using h
  have hJ : IsSkewSymmOp J := (isSkewSymmOp_iff _).mpr fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hdom : ∀ q xc0 z, CasimirDomainCondition J R G Gc K C q xc0 0 z := fun q xc0 z β ↦ by
    fin_cases β <;> simp [J, R, G, K, Gc, hC_var]
  have hbd : ∀ x t, CasimirBoundaryConditionAt C x t 0 1 := fun x t ↦
    casimirBoundaryConditionAt_of_zeroOrder (fun _ _ _ _ ↦ rfl) x t 0 1
  have hcos_int : (∫ z in (0 : ℝ)..1, Real.cos (2 * Real.pi * z)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity : 2 * Real.pi ≠ 0)]
    simp [integral_cos]
  have hcomb : ∀ q xc0, CasimirCombinedCondition G Jc Rc Gc K C q xc0 0 0 1 := fun q xc0 βc ↦ by
    fin_cases βc
    · simp [Jc, Rc, G, K, Gc, hC_var]
    · simp [Jc, Rc, G, K, Gc, hC_var, hcos_int]
  refine ⟨hJ, (isPosSemidefOp_iff _).mpr fun _ ↦ Matrix.PosSemidef.zero,
    fun _ ↦ by simp [Jc], fun _ ↦ Matrix.PosSemidef.zero, transpose_one, hC_smooth,
    fun _ _ ↦ by simp [Jc, Rc], hdom, hbd, ?_, fun q xc0 h ↦ by
      have h1 := (casimirInputObstacle_iff ..).mp h 1; simp [G, K, Gc, hC_var] at h1⟩
  intro H Hc gradHc I_t I_z t₀ x xc hH _ hI_t hI_z ht₀ hIcc hx hcl
  have hx_t0 : ContDiffOn ℝ 4 (x t₀) I_z :=
    hx.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz ↦ ⟨ht₀, hz⟩
  have hvH := continuousOn_variationalDeriv2_uIcc hI_z zero_le_one hIcc hH hx_t0
  have hcos_c : Continuous (fun z ↦ Real.cos (2 * Real.pi * z)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id')
  have hIntY : ∀ η : Fin 2, IntervalIntegrable (fun z ↦ pdePhOutput G H (x t₀) z η) volume 0 1 :=
    fun η ↦ ContinuousOn.intervalIntegrable <| by
      simp_rw [pdePhOutput_apply]
      refine continuousOn_finsetSum Finset.univ fun β _ ↦ ContinuousOn.mul ?_
        ((continuous_apply β).comp_continuousOn hvH)
      fin_cases β <;> fin_cases η
      · simpa [G] using hcos_c.continuousOn
      · simpa [G] using continuousOn_const
      · simpa [G] using continuousOn_const
      · simpa [G] using continuousOn_const
  have hIntObs : ∀ βc : Fin 2, IntervalIntegrable (fun z ↦ ∑ α : Fin 2, ∑ ξ : Fin 2,
      ∑ η : Fin 2, variationalDeriv2 C (x t₀) z α * G (jet4Eval (x t₀) z) α ξ * K ξ η *
        Gc (xc t₀) βc η) volume 0 1 := fun βc ↦ by
    fin_cases βc
    · simp [G, K, Gc, hC_var]
    · simp only [Fin.sum_univ_two, hC_var, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        zero_mul, add_zero, G, K, Gc, jet4Eval_fst, Matrix.of_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, mul_zero,
        mul_one, zero_add]
      exact (hcos_c.mul continuous_const).intervalIntegrable 0 1
  exact casimir_deriv_eq_zero_of_combined hI_t hI_z ht₀ zero_le_one hIcc
    (hC_smooth.of_le (by norm_num)) hx hcl (fun z _ ↦ hdom (x t₀) (xc t₀) z)
    (hcomb (x t₀) (xc t₀)) (hbd x t₀) hIntY hIntObs

/-- Concrete closed-loop trajectory witness inhabiting Counterexample 2 with `H(p) = q₀` and
`Hc(y) = y₁`. -/
theorem prop_casimir_conditions_necessity_spatial_witness (t₀ : ℝ) :
    let J : Jet4Space 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 1; -1, 0]
    let R : Jet4Space 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let Jc : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let Rc : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Gc : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 1; 1, 0]
    let G : Jet4Space 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun p ↦ !![Real.cos (2 * Real.pi * p.1), 0; 0, -1]
    let C : Jet2Space 2 → ℝ := fun p ↦ p.2.1 0
    let H : Jet2Space 2 → ℝ := fun p ↦ p.2.1 0
    let Hc : (Fin 2 → ℝ) → ℝ := fun y ↦ y 1
    let gradHc : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![0, 1]
    let x : ℝ → ℝ → Fin 2 → ℝ := fun t z ↦ ![-t * Real.cos (2 * Real.pi * z), -t]
    let xc : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    IsFinitePhController Jc Rc Hc gradHc ∧ ContDiff ℝ 3 H ∧
    ContDiff ℝ 4 (Function.uncurry x) ∧
    IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc 0 1 univ univ ∧
    (∀ t, casimirFunctional C (x t) (xc t) 0 0 1 = 0) ∧
    HasDerivAt (fun t ↦ casimirFunctional C (x t) (xc t) 0 0 1) 0 t₀ := by
  intro J R Jc Rc K Gc G C H Hc gradHc x xc
  have hce := prop_casimir_conditions_necessity_disproof_spatial
  have hCtrl : IsFinitePhController Jc Rc Hc gradHc :=
    (isFinitePhController_iff ..).mpr ⟨hce.2.2.1, hce.2.2.2.1, fun y ↦
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).hasFDerivAt
        (x := y)).congr_fderiv
        (by ext v; simp [Dynamics.dotProductCLM_apply, dotProduct, gradHc])⟩
  have hH_cd : ContDiff ℝ 3 H :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  have hx_cd : ContDiff ℝ 4 (Function.uncurry x) := by
    refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
    · exact contDiff_fst.neg.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))
    · exact contDiff_fst.neg
  have hH_var : ∀ q z, variationalDeriv2 H q z = ![1, 0] := fun q z ↦ by
    ext α
    have h := zeroOrder_proj_variationalDeriv2 (fun _ : ℝ ↦ 1) (0 : Fin 2) q z α
    rw [show (fun p : Jet2Space 2 ↦ (1 : ℝ) * p.2.1 0) = H from
      funext fun _ ↦ one_mul _] at h
    fin_cases α <;> simpa using h
  have hcos_int : (∫ z in (0 : ℝ)..1, Real.cos (2 * Real.pi * z)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity : 2 * Real.pi ≠ 0)]
    simp [integral_cos]
  have hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc 0 1 univ univ := by
    refine (isClosedLoopTrajectoryOn_iff ..).mpr ⟨?_, ?_⟩
    · refine (isPdePhTrajectoryOn_iff ..).mpr fun t _ z _ ↦ ?_
      have hd : HasDerivAt (fun τ ↦ x τ z) ![-Real.cos (2 * Real.pi * z), -1] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · have h0 := (hasDerivAt_id t).neg.mul_const (Real.cos (2 * Real.pi * z))
          exact (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [x])).congr_deriv
            (by simp)
        · exact ((hasDerivAt_id t).neg.congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ by simp [x])).congr_deriv (by simp)
      refine hd.congr_deriv ?_
      ext α; fin_cases α <;>
        simp [pdePhRhs_apply, coupledPlantInput_apply, Dynamics.phOutput_def,
          Matrix.mulVec_apply_eq_sum, J, R, G, K, Gc, gradHc, hH_var]
    · refine (isControllerTrajectoryOn_iff ..).mpr fun t _ ↦ ?_
      have hout : coupledControllerInput K G H (x t) 0 1 = 0 := by
        ext ξ; fin_cases ξ <;>
          simp [coupledControllerInput_apply, integratedPlantOutput_apply, pdePhOutput_apply,
            K, G, hH_var, hcos_int]
      refine (hasDerivAt_const t (0 : Fin 2 → ℝ)).congr_deriv ?_
      ext i; fin_cases i <;> simp [Dynamics.phVectorField_def, Jc, Rc, Gc, gradHc, hout]
  have hzero : ∀ t, casimirFunctional C (x t) (xc t) 0 0 1 = 0 := fun t ↦ by
    rw [casimirFunctional_def, hamiltonianFunctional_def]
    simp [C, x, xc, intervalIntegral.integral_const_mul, hcos_int]
  exact ⟨hCtrl, hH_cd, hx_cd, hcl, hzero, funext hzero ▸ hasDerivAt_const t₀ 0⟩

/-! ### 4. Sharp repaired iff characterization (`(21b) ∧ (21a+c)`) -/

private lemma contDiffOn_jet4Eval_inf {n : ℕ} {q : ℝ → Fin n → ℝ} {I_z : Set ℝ}
    (hI_z : IsOpen I_z) (hq : ContDiffOn ℝ ∞ q I_z) :
    ContDiffOn ℝ ∞ (jet4Eval q) I_z := by
  have h1 : ContDiffOn ℝ ∞ (deriv q) I_z :=
    ((contDiffOn_infty_iff_deriv_of_isOpen hI_z).mp hq).2
  have h2_eq : iteratedDeriv 2 q = deriv (deriv q) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h2 : ContDiffOn ℝ ∞ (iteratedDeriv 2 q) I_z := by
    rw [h2_eq]; exact ((contDiffOn_infty_iff_deriv_of_isOpen hI_z).mp h1).2
  have h3 : ContDiffOn ℝ ∞ (iteratedDeriv 3 q) I_z := by
    rw [iteratedDeriv_succ]; exact ((contDiffOn_infty_iff_deriv_of_isOpen hI_z).mp h2).2
  have h4 : ContDiffOn ℝ ∞ (iteratedDeriv 4 q) I_z := by
    rw [iteratedDeriv_succ]; exact ((contDiffOn_infty_iff_deriv_of_isOpen hI_z).mp h3).2
  rw [show jet4Eval q = fun z ↦ (z, q z, deriv q z, iteratedDeriv 2 q z,
    iteratedDeriv 3 q z, iteratedDeriv 4 q z) from funext (jet4Eval_def q)]
  exact contDiffOn_id.prodMk (hq.prodMk (h1.prodMk (h2.prodMk (h3.prodMk h4))))

private lemma contDiffOn_variationalDeriv2_inf {n : ℕ} {C : Jet2Space n → ℝ}
    {q : ℝ → Fin n → ℝ} {I_z : Set ℝ} (hI_z : IsOpen I_z) (hC : ContDiff ℝ ∞ C)
    (hq : ContDiffOn ℝ ∞ q I_z) (α : Fin n) :
    ContDiffOn ℝ ∞ (fun z ↦ variationalDeriv2 C q z α) I_z := by
  have hadd1 : (∞ : ℕ∞ω) + 1 = ∞ := by rw [← WithTop.coe_one]; exact_mod_cast ENat.coe_top_add_one
  have hadd2 : (∞ : ℕ∞ω) + 2 = ∞ := by rw [← one_add_one_eq_two, ← add_assoc, hadd1, hadd1]
  have hjet : ContDiffOn ℝ ∞ (jet2Eval q) I_z :=
    contDiffOn_jet2Eval_of_isOpen hI_z (by rwa [hadd2])
  have hp0 : ContDiffOn ℝ ∞ (fun z ↦ partialVal C α (jet2Eval q z)) I_z :=
    (contDiff_partialVal (k := ∞) (by rwa [hadd1]) α).comp_contDiffOn hjet
  have hp1_base : ContDiffOn ℝ ∞ (fun z ↦ partialDeriv1 C α (jet2Eval q z)) I_z :=
    (contDiff_partialDeriv1 (k := ∞) (by rwa [hadd1]) α).comp_contDiffOn hjet
  have hp1 : ContDiffOn ℝ ∞ (deriv fun z ↦ partialDeriv1 C α (jet2Eval q z)) I_z :=
    ((contDiffOn_infty_iff_deriv_of_isOpen hI_z).mp hp1_base).2
  have hp2_base : ContDiffOn ℝ ∞ (fun z ↦ partialDeriv2 C α (jet2Eval q z)) I_z :=
    (contDiff_partialDeriv2 (k := ∞) (by rwa [hadd1]) α).comp_contDiffOn hjet
  have hp2_eq : iteratedDeriv 2 (fun z ↦ partialDeriv2 C α (jet2Eval q z)) =
      deriv (deriv fun z ↦ partialDeriv2 C α (jet2Eval q z)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hp2 : ContDiffOn ℝ ∞ (iteratedDeriv 2 fun z ↦ partialDeriv2 C α (jet2Eval q z)) I_z := by
    rw [hp2_eq]
    exact ((contDiffOn_infty_iff_deriv_of_isOpen hI_z).mp
      ((contDiffOn_infty_iff_deriv_of_isOpen hI_z).mp hp2_base).2).2
  simpa only [variationalDeriv2_def] using (hp0.sub hp1).add hp2

private lemma exists_contDiff_eqOn_Icc_of_contDiffOn {ψ : ℝ → ℝ} {I_z : Set ℝ} {a b : ℝ}
    (hab : a < b) (hI_z : IsOpen I_z) (hIcc : Icc a b ⊆ I_z) (hψ : ContDiffOn ℝ ∞ ψ I_z) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ EqOn φ ψ (Icc a b) := by
  obtain ⟨δa, hδa, hball_a⟩ := Metric.isOpen_iff.mp hI_z a (hIcc (left_mem_Icc.mpr hab.le))
  obtain ⟨δb, hδb, hball_b⟩ := Metric.isOpen_iff.mp hI_z b (hIcc (right_mem_Icc.mpr hab.le))
  set δ := min δa δb
  have hδ : 0 < δ := lt_min hδa hδb
  let χ : ContDiffBump ((a + b) / 2) :=
    { rIn := (b - a) / 2, rOut := (b - a) / 2 + δ / 2
      rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  have hrOut : χ.rOut = (b - a) / 2 + δ / 2 := rfl
  have hrIn : χ.rIn = (b - a) / 2 := rfl
  have htsup : tsupport χ ⊆ I_z := by
    rw [χ.tsupport_eq]; intro w hw
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le, hrOut] at hw
    by_cases hwa : w < a
    · refine hball_a ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hwa)]
      linarith [hw.1, hδ, min_le_left δa δb]
    · by_cases hwb : w ≤ b
      · exact hIcc ⟨not_lt.mp hwa, hwb⟩
      · refine hball_b ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (not_le.mp hwb))]
        linarith [hw.2, hδ, min_le_right δa δb]
  refine ⟨fun z ↦ χ z * ψ z, contDiff_iff_contDiffAt.mpr fun z ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hz_I : z ∈ I_z
    · have hχ : ContDiffAt ℝ (⊤ : ℕ∞) χ z := χ.contDiffAt
      exact hχ.mul (hψ.contDiffAt (hI_z.mem_nhds hz_I))
    · have hev : (fun w ↦ χ w * ψ w) =ᶠ[𝓝 z] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz_I (htsup h)] with w hw
        simp [hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hz_cb : z ∈ Metric.closedBall ((a + b) / 2) χ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le, hrIn]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    dsimp only; rw [χ.one_of_mem_closedBall hz_cb, one_mul]

private lemma eqOn_Icc_zero_of_integral_sq_eq_zero {ψ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn ψ (Icc a b)) (hint : (∫ z in a..b, ψ z ^ 2) = 0) :
    ∀ z ∈ Icc a b, ψ z = 0 := by
  intro z₀ hz₀; by_contra hne
  have hcont_sq : ContinuousOn (fun z ↦ ψ z ^ 2) (Icc a b) := hcont.pow 2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcont_sq z₀ hz₀
    ((ψ z₀ ^ 2) / 2) (half_pos (sq_pos_of_ne_zero hne))
  have hsub : Ioo a b ∩ Metric.ball z₀ δ ⊆ Function.support (fun z ↦ ψ z ^ 2) ∩ Ioc a b := by
    intro w ⟨hw_oo, hw_ball⟩
    have hw_abs := hδ w (Ioo_subset_Icc_self hw_oo) (Metric.mem_ball.mp hw_ball)
    rw [Real.dist_eq, abs_sub_lt_iff] at hw_abs
    exact ⟨Function.mem_support.mpr (by linarith : 0 < ψ w ^ 2).ne', Ioo_subset_Ioc_self hw_oo⟩
  have hne_inter : (Ioo a b ∩ Metric.ball z₀ δ).Nonempty := by
    by_cases hlt : z₀ < b
    · have hm := lt_min hlt (by linarith : z₀ < z₀ + δ)
      refine ⟨(z₀ + min b (z₀ + δ)) / 2,
        ⟨by linarith [hz₀.1], by linarith [min_le_left b (z₀ + δ)]⟩, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_right b (z₀ + δ)]
    · have hzb : z₀ = b := le_antisymm hz₀.2 (not_lt.mp hlt); subst hzb
      have hm := max_lt hab (by linarith : z₀ - δ < z₀)
      refine ⟨(max a (z₀ - δ) + z₀) / 2, ⟨by linarith [le_max_left a (z₀ - δ)], by linarith⟩, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_right a (z₀ - δ)]
  have hint_pos : 0 < ∫ z in a..b, ψ z ^ 2 :=
    (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun z ↦ sq_nonneg (ψ z)) (hcont_sq.intervalIntegrable_of_Icc hab.le)).mpr
      ⟨hab, lt_of_lt_of_le ((isOpen_Ioo.inter Metric.isOpen_ball).measure_pos volume hne_inter)
        (measure_mono hsub)⟩
  linarith

section SharpChar

variable {m n nc : ℕ} {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ}
  {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
  {Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
  {Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ} {K : Matrix (Fin m) (Fin m) ℝ}
  {C : Jet2Space n → ℝ} {q : ℝ → Fin n → ℝ} {xc0 : Fin nc → ℝ} {lam : Fin nc} {a b : ℝ}

private lemma intervalIntegrable_obs_of_smooth {I_z : Set ℝ}
    (hab : a ≤ b) (hI_z : IsOpen I_z) (hIcc : Icc a b ⊆ I_z) (hq : ContDiffOn ℝ ∞ q I_z)
    (hG : ∀ α ξ, ContDiff ℝ ∞ (fun p ↦ G p α ξ)) (hC : ContDiff ℝ ∞ C) (βc : Fin nc) :
    IntervalIntegrable (fun z ↦ ∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
      variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc0 βc η) volume a b := by
  have hjet4 := contDiffOn_jet4Eval_inf hI_z hq
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hab]
  exact continuousOn_finsetSum Finset.univ fun α _ ↦
    continuousOn_finsetSum Finset.univ fun ξ _ ↦ continuousOn_finsetSum Finset.univ fun η _ ↦
      ((((contDiffOn_variationalDeriv2_inf hI_z hC hq α).continuousOn.mono hIcc).mul
        (((hG α ξ).comp_contDiffOn hjet4).continuousOn.mono hIcc)).mul
        continuousOn_const).mul continuousOn_const

private lemma domain_test_setup {I_z : Set ℝ}
    (hab : a < b) (hI_z : IsOpen I_z) (hIcc : Icc a b ⊆ I_z) (hq : ContDiffOn ℝ ∞ q I_z)
    (hJ : ∀ α β, ContDiff ℝ ∞ (fun p ↦ J p α β)) (hR : ∀ α β, ContDiff ℝ ∞ (fun p ↦ R p α β))
    (hG : ∀ α ξ, ContDiff ℝ ∞ (fun p ↦ G p α ξ)) (hC : ContDiff ℝ ∞ C) (β : Fin n) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ z ∈ Icc a b, φ z =
        (∑ α : Fin n, variationalDeriv2 C q z α * (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
          ∑ ξ : Fin m, ∑ η : Fin m, Gc xc0 lam ξ * K ξ η * G (jet4Eval q z) β η) ∧
      ContinuousOn (fun z ↦
        (∑ α : Fin n, variationalDeriv2 C q z α * (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
          ∑ ξ : Fin m, ∑ η : Fin m, Gc xc0 lam ξ * K ξ η * G (jet4Eval q z) β η) (Icc a b) := by
  have hjet4 := contDiffOn_jet4Eval_inf hI_z hq
  have hψ_cd : ContDiffOn ℝ ∞ (fun z ↦
      (∑ α : Fin n, variationalDeriv2 C q z α * (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
        ∑ ξ : Fin m, ∑ η : Fin m, Gc xc0 lam ξ * K ξ η * G (jet4Eval q z) β η) I_z :=
    (ContDiffOn.sum fun α _ ↦ (contDiffOn_variationalDeriv2_inf hI_z hC hq α).mul
      (((hJ α β).comp_contDiffOn hjet4).sub ((hR α β).comp_contDiffOn hjet4))).add
      (ContDiffOn.sum fun ξ _ ↦ ContDiffOn.sum fun η _ ↦
        contDiffOn_const.mul ((hG β η).comp_contDiffOn hjet4))
  obtain ⟨φ, hφ_cd, hφ_eq⟩ := exists_contDiff_eqOn_Icc_of_contDiffOn hab hI_z hIcc hψ_cd
  exact ⟨φ, hφ_cd, hφ_eq, hψ_cd.continuousOn.mono hIcc⟩

private lemma domainCondition_of_bump_rate {β : Fin n} {φ : ℝ → ℝ} (hab : a < b)
    (hφ_eq : ∀ z ∈ Icc a b, φ z =
      (∑ α : Fin n, variationalDeriv2 C q z α * (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
        ∑ ξ : Fin m, ∑ η : Fin m, Gc xc0 lam ξ * K ξ η * G (jet4Eval q z) β η)
    (hψ_cont : ContinuousOn (fun z ↦
      (∑ α : Fin n, variationalDeriv2 C q z α * (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
        ∑ ξ : Fin m, ∑ η : Fin m, Gc xc0 lam ξ * K ξ η * G (jet4Eval q z) β η) (Icc a b))
    (hrate : casimirPowerRate J R G Jc Rc Gc K C q xc0
      (fun p : Jet2Space n ↦ φ p.1 * p.2.1 β) 0 lam a b = 0) :
    ∀ z ∈ Icc a b,
      (∑ α : Fin n, variationalDeriv2 C q z α * (J (jet4Eval q z) α β - R (jet4Eval q z) α β)) +
        ∑ ξ : Fin m, ∑ η : Fin m, Gc xc0 lam ξ * K ξ η * G (jet4Eval q z) β η = 0 := by
  rw [casimirPowerRate_def] at hrate
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
    intervalIntegral.integral_zero, sub_zero] at hrate
  have hint_sq : (∫ w in a..b, ((∑ α : Fin n, variationalDeriv2 C q w α *
        (J (jet4Eval q w) α β - R (jet4Eval q w) α β)) +
      ∑ ξ : Fin m, ∑ η : Fin m, Gc xc0 lam ξ * K ξ η * G (jet4Eval q w) β η) ^ 2) = 0 := by
    rw [← hrate]; refine intervalIntegral.integral_congr fun w hw ↦ ?_
    have hw' : w ∈ Icc a b := by rwa [uIcc_of_le hab.le] at hw
    have hsum : ∀ (f : Fin n → ℝ), (∑ γ : Fin n, f γ * (if β = γ then φ w else 0)) =
        f β * φ w := fun f ↦
      (Finset.sum_eq_single β (fun γ _ hne ↦ by simp [hne.symm]) (by simp)).trans (by simp)
    simp_rw [zeroOrder_proj_variationalDeriv2]; rw [hsum, hφ_eq w hw', sq]
  exact eqOn_Icc_zero_of_integral_sq_eq_zero hab hψ_cont hint_sq

/-- **Sharp repaired characterization of `casimirPowerRate = 0`**:
given `a < b` and smooth `(J, R, G, C, q)` on an open neighborhood `I_z ⊇ [a, b]`,
`casimirPowerRate` vanishes for all smooth `H` with zero boundary operators at `{a, b}` and all
`C^1` `(Hc, gradHc)` iff `CasimirDomainCondition` (Eq. (21b)) and `CasimirCombinedCondition`
(Eqs. (21a)+(21c)) hold on `[a, b]`. -/
theorem casimirPowerRate_eq_zero_iff {I_z : Set ℝ}
    (hab : a < b) (hI_z : IsOpen I_z) (hIcc : Icc a b ⊆ I_z) (hq : ContDiffOn ℝ ∞ q I_z)
    (hJ : ∀ α β, ContDiff ℝ ∞ (fun p ↦ J p α β)) (hR : ∀ α β, ContDiff ℝ ∞ (fun p ↦ R p α β))
    (hG : ∀ α ξ, ContDiff ℝ ∞ (fun p ↦ G p α ξ)) (hC : ContDiff ℝ ∞ C) :
    (∀ (H : Jet2Space n → ℝ) (Hc : (Fin nc → ℝ) → ℝ) (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)),
      ContDiff ℝ ∞ H →
      (∀ z ∈ ({a, b} : Set ℝ), ∀ α, boundaryOp1 H q z α = 0 ∧ boundaryOp2 H q z α = 0) →
      (∀ y, HasFDerivAt Hc (Dynamics.dotProductCLM (gradHc y)) y) →
      casimirPowerRate J R G Jc Rc Gc K C q xc0 H gradHc lam a b = 0) ↔
    (∀ z ∈ Icc a b, CasimirDomainCondition J R G Gc K C q xc0 lam z) ∧
      CasimirCombinedCondition G Jc Rc Gc K C q xc0 lam a b := by
  have hIntObs : ∀ βc : Fin nc, IntervalIntegrable (fun z ↦ ∑ α : Fin n, ∑ ξ : Fin m,
      ∑ η : Fin m, variationalDeriv2 C q z α * G (jet4Eval q z) α ξ * K ξ η * Gc xc0 βc η)
      volume a b := fun βc ↦ intervalIntegrable_obs_of_smooth hab.le hI_z hIcc hq hG hC βc
  constructor
  · intro hforall
    refine ⟨fun z hz β ↦ ?_, fun βc ↦ ?_⟩
    · obtain ⟨φ, hφ_cd, hφ_eq, hψ_cont⟩ :=
        domain_test_setup hab hI_z hIcc hq hJ hR hG hC β (Gc := Gc) (K := K) (xc0 := xc0)
          (lam := lam)
      let H : Jet2Space n → ℝ := fun p ↦ φ p.1 * p.2.1 β
      have hH_cd : ContDiff ℝ ∞ H := (hφ_cd.comp contDiff_fst).mul
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) β).contDiff.comp
          (contDiff_fst.comp contDiff_snd))
      have hrate := hforall H (0 : (Fin nc → ℝ) → ℝ) (0 : (Fin nc → ℝ) → Fin nc → ℝ) hH_cd
        (fun w _ α ↦ ⟨boundaryOp1_eq_zero_of_zeroOrder (fun _ _ _ _ ↦ rfl) q w α,
          boundaryOp2_eq_zero_of_zeroOrder (fun _ _ _ _ ↦ rfl) q w α⟩)
        (fun y ↦ (hasFDerivAt_const (0 : ℝ) y).congr_fderiv
          (by ext v; simp [Dynamics.dotProductCLM_apply]))
      exact domainCondition_of_bump_rate hab hφ_eq hψ_cont hrate z hz
    · have hrate := hforall 0 (fun y ↦ y βc) (fun _ ↦ Pi.single βc 1) contDiff_const
        (fun w _ α ↦ ⟨boundaryOp1_zero q w α, boundaryOp2_zero q w α⟩) fun y ↦
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin nc) (φ := fun _ ↦ ℝ)
            βc).hasFDerivAt (x := y)).congr_fderiv
            (by ext v; simp [Dynamics.dotProductCLM_apply, dotProduct, Pi.single_apply])
      rw [casimirPowerRate_eq_combined J R G Jc Rc Gc K C q xc0 0 (fun _ ↦ Pi.single βc 1) lam a b
        hIntObs] at hrate
      simpa [variationalDeriv2_zero, mul_ite, Pi.single_apply] using hrate
  · rintro ⟨hdom, hcomb⟩ H Hc gradHc _ _ _
    exact casimirPowerRate_eq_zero_of_combined (by rwa [uIcc_of_le hab.le]) hcomb hIntObs

end SharpChar

private lemma affine_closedLoop_trajectory {m n nc : ℕ}
    {J₀ R₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} {G₀ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {Jc₀ Rc₀ : Matrix (Fin nc) (Fin nc) ℝ} {Gc₀ : Matrix (Fin nc) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {H : Jet2Space n → ℝ}
    {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)} {q v : ℝ → Fin n → ℝ} {xc0 vc : Fin nc → ℝ}
    {I_z : Set ℝ} {a b t₀ : ℝ} (hq : ContDiffOn ℝ ∞ q I_z) (hv : ContDiff ℝ ∞ v)
    (hpde : ∀ t z, v z = pdePhRhs (fun p ↦ J₀ p.1) (fun p ↦ R₀ p.1) (fun p ↦ G₀ p.1) H
      (fun z ↦ q z + (t - t₀) • v z) (coupledPlantInput K Gc₀ gradHc (xc0 + (t - t₀) • vc)) z)
    (hode : ∀ t, vc = Dynamics.phVectorField Jc₀ Rc₀ Gc₀ gradHc (xc0 + (t - t₀) • vc)
      (coupledControllerInput K (fun p ↦ G₀ p.1) H (fun z ↦ q z + (t - t₀) • v z) a b)) :
    ContDiffOn ℝ 4 (Function.uncurry fun t z ↦ q z + (t - t₀) • v z) (univ ×ˢ I_z) ∧
      (fun z ↦ q z + (t₀ - t₀) • v z) = q ∧ (xc0 + (t₀ - t₀) • vc) = xc0 ∧
      IsClosedLoopTrajectoryOn (fun p ↦ J₀ p.1) (fun p ↦ R₀ p.1) (fun p ↦ G₀ p.1) H
        (fun _ ↦ Jc₀) (fun _ ↦ Rc₀) (fun _ ↦ Gc₀) gradHc K
        (fun t z ↦ q z + (t - t₀) • v z) (fun t ↦ xc0 + (t - t₀) • vc) a b univ I_z := by
  have hx1 : ContDiffOn ℝ 4 (fun p : ℝ × ℝ ↦ q p.2) (univ ×ˢ I_z) :=
    (hq.of_le (by norm_num)).comp contDiffOn_snd fun _ h ↦ h.2
  have hx2 : ContDiffOn ℝ 4 (fun p : ℝ × ℝ ↦ (p.1 - t₀) • v p.2) (univ ×ˢ I_z) :=
    (contDiffOn_fst.sub contDiffOn_const).smul
      ((hv.of_le (by norm_num)).contDiffOn.comp contDiffOn_snd fun _ h ↦ h.2)
  refine ⟨hx1.add hx2, funext fun _ ↦ by simp, by simp,
    (isClosedLoopTrajectoryOn_iff ..).mpr ⟨?_, ?_⟩⟩
  · refine (isPdePhTrajectoryOn_iff ..).mpr fun t _ z _ ↦ ?_
    have hd0 := (hasDerivAt_const t (q z)).add (((hasDerivAt_id t).sub_const t₀).smul_const (v z))
    have hd : HasDerivAt (fun τ ↦ q z + (τ - t₀) • v z) (v z) t :=
      (hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    exact hd.congr_deriv (hpde t z)
  · refine (isControllerTrajectoryOn_iff ..).mpr fun t _ ↦ ?_
    have hd0 := (hasDerivAt_const t xc0).add (((hasDerivAt_id t).sub_const t₀).smul_const vc)
    have hd : HasDerivAt (fun τ ↦ xc0 + (τ - t₀) • vc) vc t :=
      (hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    exact hd.congr_deriv (hode t)

private lemma continuousOn_spatial_jet4Eval {n p q' : ℕ}
    {A : ℝ → Matrix (Fin p) (Fin q') ℝ} (hA : ∀ i j, ContDiff ℝ ∞ (fun z ↦ A z i j))
    (x₀ : ℝ → Fin n → ℝ) (a b : ℝ) :
    ContinuousOn (fun z ↦ A (jet4Eval x₀ z).1) (Icc a b) := by
  simpa [jet4Eval_fst] using (continuous_matrix fun i j ↦ (hA i j).continuous).continuousOn

private lemma intervalIntegrable_obs_spatial {m n nc : ℕ}
    {G₀ : ℝ → Matrix (Fin n) (Fin m) ℝ} {Gc₀ : Matrix (Fin nc) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {C : Jet2Space n → ℝ}
    {q : ℝ → Fin n → ℝ} {xc0 : Fin nc → ℝ} {I_z : Set ℝ} {a b : ℝ}
    (hab : a ≤ b) (hI_z : IsOpen I_z) (hIcc : Icc a b ⊆ I_z) (hq : ContDiffOn ℝ ∞ q I_z)
    (hG₀ : ∀ α ξ, ContDiff ℝ ∞ (fun z ↦ G₀ z α ξ)) (hC : ContDiff ℝ ∞ C) (βc : Fin nc) :
    IntervalIntegrable (fun z ↦ ∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
      variationalDeriv2 C q z α * (fun p : Jet4Space n ↦ G₀ p.1) (jet4Eval q z) α ξ *
        K ξ η * (fun _ : Fin nc → ℝ ↦ Gc₀) xc0 βc η) volume a b :=
  intervalIntegrable_obs_of_smooth (G := fun p ↦ G₀ p.1) (Gc := fun _ ↦ Gc₀) (xc0 := xc0)
    hab hI_z hIcc hq (fun α ξ ↦ (hG₀ α ξ).comp contDiff_fst) hC βc

private lemma casimirBoundaryConditionAt_of_pair {n : ℕ} {C : Jet2Space n → ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {q : ℝ → Fin n → ℝ} {t₀ a b : ℝ} (hx0 : x t₀ = q)
    (hC_bd : ∀ z ∈ ({a, b} : Set ℝ), ∀ α,
      boundaryOp1 C q z α = 0 ∧ boundaryOp2 C q z α = 0) :
    CasimirBoundaryConditionAt C x t₀ a b :=
  casimirBoundaryConditionAt_of_boundaryOp_eq_zero
    (fun α ↦ by rw [hx0]; exact (hC_bd a (by simp) α).1)
    (fun α ↦ by rw [hx0]; exact (hC_bd b (by simp) α).1)
    (fun α ↦ by rw [hx0]; exact (hC_bd a (by simp) α).2)
    (fun α ↦ by rw [hx0]; exact (hC_bd b (by simp) α).2)

private lemma domainCondition_of_invariant_spatial {m n nc : ℕ}
    {J₀ R₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} {G₀ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {Jc₀ Rc₀ : Matrix (Fin nc) (Fin nc) ℝ} {Gc₀ : Matrix (Fin nc) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {C : Jet2Space n → ℝ}
    {q : ℝ → Fin n → ℝ} {xc0 : Fin nc → ℝ} {lam : Fin nc} {I_z : Set ℝ} {a b t₀ : ℝ}
    (hab : a < b) (hI_z : IsOpen I_z) (hIcc : Icc a b ⊆ I_z) (hq : ContDiffOn ℝ ∞ q I_z)
    (hJ₀ : ∀ α β, ContDiff ℝ ∞ (fun z ↦ J₀ z α β))
    (hR₀ : ∀ α β, ContDiff ℝ ∞ (fun z ↦ R₀ z α β))
    (hG₀ : ∀ α ξ, ContDiff ℝ ∞ (fun z ↦ G₀ z α ξ)) (hC : ContDiff ℝ ∞ C)
    (hC_bd : ∀ z ∈ ({a, b} : Set ℝ), ∀ α, boundaryOp1 C q z α = 0 ∧ boundaryOp2 C q z α = 0)
    (htraj : ∀ (H : Jet2Space n → ℝ) (Hc : (Fin nc → ℝ) → ℝ)
      (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)) (x : ℝ → ℝ → Fin n → ℝ) (xc : ℝ → Fin nc → ℝ),
      ContDiff ℝ ∞ H →
      (∀ z ∈ ({a, b} : Set ℝ), ∀ α, boundaryOp1 H q z α = 0 ∧ boundaryOp2 H q z α = 0) →
      (∀ y, HasFDerivAt Hc (Dynamics.dotProductCLM (gradHc y)) y) →
      ContDiffOn ℝ 4 (Function.uncurry x) (univ ×ˢ I_z) → x t₀ = q → xc t₀ = xc0 →
      IsClosedLoopTrajectoryOn (fun p ↦ J₀ p.1) (fun p ↦ R₀ p.1) (fun p ↦ G₀ p.1) H
        (fun _ ↦ Jc₀) (fun _ ↦ Rc₀) (fun _ ↦ Gc₀) gradHc K x xc a b univ I_z →
      HasDerivAt (fun t ↦ casimirFunctional C (x t) (xc t) lam a b) 0 t₀)
    (z : ℝ) (hz : z ∈ Icc a b) :
    CasimirDomainCondition (fun p ↦ J₀ p.1) (fun p ↦ R₀ p.1) (fun p ↦ G₀ p.1)
      (fun _ ↦ Gc₀) K C q xc0 lam z := by
  intro β
  have hJ_c : ∀ α β, ContDiff ℝ ∞ (fun p : Jet4Space n ↦ J₀ p.1 α β) := fun α β ↦
    (hJ₀ α β).comp contDiff_fst
  have hR_c : ∀ α β, ContDiff ℝ ∞ (fun p : Jet4Space n ↦ R₀ p.1 α β) := fun α β ↦
    (hR₀ α β).comp contDiff_fst
  have hG_c : ∀ α ξ, ContDiff ℝ ∞ (fun p : Jet4Space n ↦ G₀ p.1 α ξ) := fun α ξ ↦
    (hG₀ α ξ).comp contDiff_fst
  obtain ⟨φ, hφ_cd, hφ_eq, hψ_cont⟩ := domain_test_setup
    (J := fun p ↦ J₀ p.1) (R := fun p ↦ R₀ p.1) (G := fun p ↦ G₀ p.1)
    (Gc := fun _ ↦ Gc₀) (K := K) (xc0 := xc0) (lam := lam)
    hab hI_z hIcc hq hJ_c hR_c hG_c hC β
  let H : Jet2Space n → ℝ := fun p ↦ φ p.1 * p.2.1 β
  have hH_cd : ContDiff ℝ ∞ H := (hφ_cd.comp contDiff_fst).mul
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) β).contDiff.comp
      (contDiff_fst.comp contDiff_snd))
  let v : ℝ → Fin n → ℝ :=
    fun w ↦ pdePhRhs (fun p ↦ J₀ p.1) (fun p ↦ R₀ p.1) (fun p ↦ G₀ p.1) H q 0 w
  let vc : Fin nc → ℝ := Dynamics.phVectorField Jc₀ Rc₀ Gc₀ 0 xc0
    (coupledControllerInput K (fun p : Jet4Space n ↦ G₀ p.1) H q a b)
  have hv_cd : ContDiff ℝ ∞ v := contDiff_pi.mpr fun α ↦ by
    have hveq : (fun w ↦ v w α) = fun w ↦
        ∑ γ : Fin n, (J₀ w α γ - R₀ w α γ) * (if β = γ then φ w else 0) :=
      funext fun w ↦ by simp [v, H, pdePhRhs_apply, zeroOrder_proj_variationalDeriv2]
    rw [hveq]; refine ContDiff.sum fun γ _ ↦ ?_
    by_cases hbg : β = γ
    · simpa [hbg] using ((hJ₀ α γ).sub (hR₀ α γ)).mul hφ_cd
    · simpa [hbg] using contDiff_const
  obtain ⟨hx_cd, hx0, hxc0, hcl⟩ := affine_closedLoop_trajectory
    (J₀ := J₀) (R₀ := R₀) (G₀ := G₀) (Jc₀ := Jc₀) (Rc₀ := Rc₀) (Gc₀ := Gc₀) (K := K) (H := H)
    (gradHc := 0) (q := q) (v := v) (xc0 := xc0) (vc := vc) (a := a) (b := b) (t₀ := t₀)
    hq hv_cd
    (fun t w ↦ by ext α; simp [v, H, pdePhRhs_apply, coupledPlantInput_def,
      Dynamics.phOutput_def, zeroOrder_proj_variationalDeriv2])
    (fun t ↦ by
      have hout : coupledControllerInput K (fun p : Jet4Space n ↦ G₀ p.1) H
          (fun w ↦ q w + (t - t₀) • v w) a b =
          coupledControllerInput K (fun p : Jet4Space n ↦ G₀ p.1) H q a b := by
        ext ξ; simp only [H, coupledControllerInput_apply, integratedPlantOutput_apply,
          pdePhOutput_apply, jet4Eval_fst, zeroOrder_proj_variationalDeriv2]
      simp [vc, hout, Dynamics.phVectorField_def])
  have hd := htraj H (0 : (Fin nc → ℝ) → ℝ) (0 : (Fin nc → ℝ) → Fin nc → ℝ) _ _ hH_cd
    (fun w _ α ↦ ⟨boundaryOp1_eq_zero_of_zeroOrder (fun _ _ _ _ ↦ rfl) q w α,
      boundaryOp2_eq_zero_of_zeroOrder (fun _ _ _ _ ↦ rfl) q w α⟩)
    (fun y ↦ (hasFDerivAt_const (0 : ℝ) y).congr_fderiv
      (by ext w; simp [Dynamics.dotProductCLM_apply]))
    hx_cd hx0 hxc0 hcl
  have hd_ref := hasDerivAt_casimirFunctional_of_continuousOn (lam := lam) isOpen_univ hI_z
    (mem_univ t₀) hab.le hIcc (hC.of_le (by norm_num)) (hH_cd.of_le (by norm_num)) hx_cd hcl
    (continuousOn_spatial_jet4Eval hJ₀ _ a b) (continuousOn_spatial_jet4Eval hR₀ _ a b)
    (continuousOn_spatial_jet4Eval hG₀ _ a b)
  have hrate : casimirPowerRate (fun p ↦ J₀ p.1) (fun p ↦ R₀ p.1) (fun p ↦ G₀ p.1)
      (fun _ ↦ Jc₀) (fun _ ↦ Rc₀) (fun _ ↦ Gc₀) K C q xc0 H 0 lam a b = 0 := by
    have hu := hd_ref.unique hd
    have hbd := casimirBoundaryConditionAt_of_pair
      (x := fun t z ↦ q z + (t - t₀) • v z) (t₀ := t₀) hx0 hC_bd
    rwa [hx0, hxc0, (casimirBoundaryConditionAt_iff ..).mp hbd, add_zero] at hu
  exact domainCondition_of_bump_rate (J := fun p ↦ J₀ p.1) (R := fun p ↦ R₀ p.1)
    (G := fun p ↦ G₀ p.1) (Gc := fun _ ↦ Gc₀) hab hφ_eq hψ_cont hrate z hz

private lemma combinedCondition_of_invariant_spatial {m n nc : ℕ}
    {J₀ R₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} {G₀ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {Jc₀ Rc₀ : Matrix (Fin nc) (Fin nc) ℝ} {Gc₀ : Matrix (Fin nc) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {C : Jet2Space n → ℝ}
    {q : ℝ → Fin n → ℝ} {xc0 : Fin nc → ℝ} {lam : Fin nc} {I_z : Set ℝ} {a b t₀ : ℝ}
    (hab : a < b) (hI_z : IsOpen I_z) (hIcc : Icc a b ⊆ I_z) (hq : ContDiffOn ℝ ∞ q I_z)
    (hJ₀ : ∀ α β, ContDiff ℝ ∞ (fun z ↦ J₀ z α β))
    (hR₀ : ∀ α β, ContDiff ℝ ∞ (fun z ↦ R₀ z α β))
    (hG₀ : ∀ α ξ, ContDiff ℝ ∞ (fun z ↦ G₀ z α ξ)) (hC : ContDiff ℝ ∞ C)
    (hC_bd : ∀ z ∈ ({a, b} : Set ℝ), ∀ α, boundaryOp1 C q z α = 0 ∧ boundaryOp2 C q z α = 0)
    (htraj : ∀ (H : Jet2Space n → ℝ) (Hc : (Fin nc → ℝ) → ℝ)
      (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)) (x : ℝ → ℝ → Fin n → ℝ) (xc : ℝ → Fin nc → ℝ),
      ContDiff ℝ ∞ H →
      (∀ z ∈ ({a, b} : Set ℝ), ∀ α, boundaryOp1 H q z α = 0 ∧ boundaryOp2 H q z α = 0) →
      (∀ y, HasFDerivAt Hc (Dynamics.dotProductCLM (gradHc y)) y) →
      ContDiffOn ℝ 4 (Function.uncurry x) (univ ×ˢ I_z) → x t₀ = q → xc t₀ = xc0 →
      IsClosedLoopTrajectoryOn (fun p ↦ J₀ p.1) (fun p ↦ R₀ p.1) (fun p ↦ G₀ p.1) H
        (fun _ ↦ Jc₀) (fun _ ↦ Rc₀) (fun _ ↦ Gc₀) gradHc K x xc a b univ I_z →
      HasDerivAt (fun t ↦ casimirFunctional C (x t) (xc t) lam a b) 0 t₀) :
    CasimirCombinedCondition (fun p ↦ G₀ p.1) (fun _ ↦ Jc₀) (fun _ ↦ Rc₀)
      (fun _ ↦ Gc₀) K C q xc0 lam a b := by
  intro βc
  let gradHc : (Fin nc → ℝ) → (Fin nc → ℝ) := fun _ ↦ Pi.single βc 1
  let v : ℝ → Fin n → ℝ := fun z ↦ G₀ z *ᵥ coupledPlantInput K Gc₀ gradHc xc0
  let vc : Fin nc → ℝ := Dynamics.phVectorField Jc₀ Rc₀ Gc₀ gradHc xc0 0
  have hv_cd : ContDiff ℝ ∞ v := contDiff_pi.mpr fun α ↦ by
    simp only [v, Matrix.mulVec_apply_eq_sum]
    exact ContDiff.sum fun ξ _ ↦ (hG₀ α ξ).mul contDiff_const
  obtain ⟨hx_cd, hx0, hxc0, hcl⟩ := affine_closedLoop_trajectory
    (J₀ := J₀) (R₀ := R₀) (G₀ := G₀) (Jc₀ := Jc₀) (Rc₀ := Rc₀) (Gc₀ := Gc₀) (K := K) (H := 0)
    (gradHc := gradHc) (q := q) (v := v) (xc0 := xc0) (vc := vc) (a := a) (b := b) (t₀ := t₀)
    hq hv_cd
    (fun t z ↦ by
      ext α
      simp [v, pdePhRhs_apply, variationalDeriv2_zero, coupledPlantInput_apply,
        Matrix.mulVec_apply_eq_sum, Dynamics.phOutput_def, gradHc, mul_neg,
        Finset.sum_neg_distrib])
    (fun t ↦ by
      have hout : coupledControllerInput K (fun p : Jet4Space n ↦ G₀ p.1) 0
          (fun z ↦ q z + (t - t₀) • v z) a b = 0 := by
        ext ξ; simp [coupledControllerInput_apply, pdePhOutput_apply, variationalDeriv2_zero]
      simp [vc, hout, Dynamics.phVectorField_def, gradHc])
  have hd := htraj 0 (fun y ↦ y βc) gradHc _ _ contDiff_const
    (fun w _ α ↦ ⟨boundaryOp1_zero q w α, boundaryOp2_zero q w α⟩)
    (fun y ↦ ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin nc) (φ := fun _ ↦ ℝ)
      βc).hasFDerivAt (x := y)).congr_fderiv
      (by ext w; simp [Dynamics.dotProductCLM_apply, dotProduct, Pi.single_apply, gradHc]))
    hx_cd hx0 hxc0 hcl
  have hd_ref := hasDerivAt_casimirFunctional_of_continuousOn (lam := lam) isOpen_univ hI_z
    (mem_univ t₀) hab.le hIcc (hC.of_le (by norm_num)) contDiff_const hx_cd hcl
    (continuousOn_spatial_jet4Eval hJ₀ _ a b) (continuousOn_spatial_jet4Eval hR₀ _ a b)
    (continuousOn_spatial_jet4Eval hG₀ _ a b)
  have hrate : casimirPowerRate (fun p ↦ J₀ p.1) (fun p ↦ R₀ p.1) (fun p ↦ G₀ p.1)
      (fun _ ↦ Jc₀) (fun _ ↦ Rc₀) (fun _ ↦ Gc₀) K C q xc0 0 gradHc lam a b = 0 := by
    have hu := hd_ref.unique hd
    have hbd := casimirBoundaryConditionAt_of_pair
      (x := fun t z ↦ q z + (t - t₀) • v z) (t₀ := t₀) hx0 hC_bd
    rwa [hx0, hxc0, (casimirBoundaryConditionAt_iff ..).mp hbd, add_zero] at hu
  have hIntObs := intervalIntegrable_obs_spatial (Gc₀ := Gc₀) (K := K) (C := C) (xc0 := xc0)
    hab.le hI_z hIcc hq hG₀ hC
  rw [casimirPowerRate_eq_combined (fun p ↦ J₀ p.1) (fun p ↦ R₀ p.1) (fun p ↦ G₀ p.1)
    (fun _ ↦ Jc₀) (fun _ ↦ Rc₀) (fun _ ↦ Gc₀) K C q xc0 0 gradHc lam a b hIntObs] at hrate
  simpa [variationalDeriv2_zero, mul_ite, Pi.single_apply, gradHc] using hrate

/-- Closed-loop trajectory equivalence for spatial `(J₀, R₀, G₀)`, constant `(Jc₀, Rc₀, Gc₀)`,
and `C` with vanishing boundary operators on `{a, b}` along `q` (e.g. any zero-order `C`). -/
theorem casimir_invariant_iff_combined {m n nc : ℕ}
    {J₀ R₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} {G₀ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {Jc₀ Rc₀ : Matrix (Fin nc) (Fin nc) ℝ} {Gc₀ : Matrix (Fin nc) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {C : Jet2Space n → ℝ}
    {q : ℝ → Fin n → ℝ} {xc0 : Fin nc → ℝ} {lam : Fin nc} {I_z : Set ℝ} {a b t₀ : ℝ}
    (hab : a < b) (hI_z : IsOpen I_z) (hIcc : Icc a b ⊆ I_z) (hq : ContDiffOn ℝ ∞ q I_z)
    (hJ₀ : ∀ α β, ContDiff ℝ ∞ (fun z ↦ J₀ z α β))
    (hR₀ : ∀ α β, ContDiff ℝ ∞ (fun z ↦ R₀ z α β))
    (hG₀ : ∀ α ξ, ContDiff ℝ ∞ (fun z ↦ G₀ z α ξ)) (hC : ContDiff ℝ ∞ C)
    (hC_bd : ∀ z ∈ ({a, b} : Set ℝ), ∀ α, boundaryOp1 C q z α = 0 ∧ boundaryOp2 C q z α = 0) :
    (∀ (H : Jet2Space n → ℝ) (Hc : (Fin nc → ℝ) → ℝ) (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ))
      (x : ℝ → ℝ → Fin n → ℝ) (xc : ℝ → Fin nc → ℝ),
      ContDiff ℝ ∞ H →
      (∀ z ∈ ({a, b} : Set ℝ), ∀ α, boundaryOp1 H q z α = 0 ∧ boundaryOp2 H q z α = 0) →
      (∀ y, HasFDerivAt Hc (Dynamics.dotProductCLM (gradHc y)) y) →
      ContDiffOn ℝ 4 (Function.uncurry x) (univ ×ˢ I_z) → x t₀ = q → xc t₀ = xc0 →
      IsClosedLoopTrajectoryOn (fun p ↦ J₀ p.1) (fun p ↦ R₀ p.1) (fun p ↦ G₀ p.1) H
        (fun _ ↦ Jc₀) (fun _ ↦ Rc₀) (fun _ ↦ Gc₀) gradHc K x xc a b univ I_z →
      HasDerivAt (fun t ↦ casimirFunctional C (x t) (xc t) lam a b) 0 t₀) ↔
    (∀ z ∈ Icc a b, CasimirDomainCondition (fun p ↦ J₀ p.1) (fun p ↦ R₀ p.1) (fun p ↦ G₀ p.1)
      (fun _ ↦ Gc₀) K C q xc0 lam z) ∧
    CasimirCombinedCondition (fun p ↦ G₀ p.1) (fun _ ↦ Jc₀) (fun _ ↦ Rc₀)
      (fun _ ↦ Gc₀) K C q xc0 lam a b := by
  constructor
  · intro htraj
    exact ⟨domainCondition_of_invariant_spatial hab hI_z hIcc hq hJ₀ hR₀ hG₀ hC hC_bd htraj,
      combinedCondition_of_invariant_spatial hab hI_z hIcc hq hJ₀ hR₀ hG₀ hC hC_bd htraj⟩
  · rintro ⟨hdom, hcomb⟩ H Hc gradHc x xc hH_cd _ _ hx_cd hx0 hxc0 hcl
    have hd := hasDerivAt_casimirFunctional_of_continuousOn (lam := lam) isOpen_univ hI_z
      (mem_univ t₀) hab.le hIcc (hC.of_le (by norm_num)) (hH_cd.of_le (by norm_num)) hx_cd hcl
      (continuousOn_spatial_jet4Eval hJ₀ _ a b) (continuousOn_spatial_jet4Eval hR₀ _ a b)
      (continuousOn_spatial_jet4Eval hG₀ _ a b)
    have hIntObs := intervalIntegrable_obs_spatial (Gc₀ := Gc₀) (K := K) (C := C) (xc0 := xc0)
      hab.le hI_z hIcc hq hG₀ hC
    have hrate : casimirPowerRate (fun p ↦ J₀ p.1) (fun p ↦ R₀ p.1) (fun p ↦ G₀ p.1)
        (fun _ ↦ Jc₀) (fun _ ↦ Rc₀) (fun _ ↦ Gc₀) K C (x t₀) (xc t₀) H gradHc lam a b = 0 := by
      rw [hx0, hxc0]
      exact casimirPowerRate_eq_zero_of_combined (by rwa [uIcc_of_le hab.le]) hcomb hIntObs
    have hbd := casimirBoundaryConditionAt_of_pair hx0 hC_bd
    rwa [hrate, (casimirBoundaryConditionAt_iff ..).mp hbd, add_zero] at hd

end Papers.arxiv_1811_09672
