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

public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import Papers.arxiv_1811_09672.PortHamiltonianSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Infinite-Finite Power-Conserving Interconnection and Closed-Loop Energy Balance

Formalizes Section 4.1 (Eqs. (17)–(19) and Remark 2) of Malzer, Rams, and Schöberl
(`arXiv:1811.09672v1`): finite-dimensional port-Hamiltonian controllers, spatial output integration
and power-conserving infinite-finite interconnection, the closed-loop PDE-ODE system, exact
closed-loop Hamiltonian derivative and Lyapunov non-increase, plus a non-vacuity witness pairing
the `[0, 1]` sine-mode beam plant with a dissipative one-state controller.

## Main declarations

- `Papers.arxiv_1811_09672.IsFinitePhController`,
  `Papers.arxiv_1811_09672.IsControllerTrajectoryOn`,
  `Papers.arxiv_1811_09672.hasDerivAt_controllerHamiltonian`:
  finite-dimensional port-Hamiltonian controller (Eq. (17)) and energy balance.
- `Papers.arxiv_1811_09672.integratedPlantOutput`,
  `Papers.arxiv_1811_09672.coupledControllerInput`,
  `Papers.arxiv_1811_09672.coupledPlantInput`,
  `Papers.arxiv_1811_09672.coupling_power_conserving_iff_isSymm`,
  `Papers.arxiv_1811_09672.coupling_power_conserving`:
  spatial output integration and power-conserving coupling (Eqs. (18)–(19)).
- `Papers.arxiv_1811_09672.closedLoopHamiltonian`,
  `Papers.arxiv_1811_09672.IsClosedLoopTrajectoryOn`,
  `Papers.arxiv_1811_09672.hasDerivAt_closedLoopHamiltonian`,
  `Papers.arxiv_1811_09672.deriv_closedLoopHamiltonian_nonpos`,
  `Papers.arxiv_1811_09672.closedLoopHamiltonian_antitoneOn`,
  `Papers.arxiv_1811_09672.closedLoopHamiltonian_pos_of_pos`:
  closed-loop PDE-ODE trajectory predicate, exact energy balance, and Lyapunov non-increase.
- `Papers.arxiv_1811_09672.nonvacuity_closedLoop_witness`:
  concrete non-vacuity witness with strict closed-loop energy decay on `[0, 1]`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_1811_09672

/-! ### 1. Finite-dimensional port-Hamiltonian controller (Eq. (17)) -/

/-- State-dependent finite-dimensional port-Hamiltonian controller structure (Eq. (17)):
skew-symmetric `Jc`, positive-semidefinite `Rc`, and Hamiltonian `Hc` with gradient `gradHc`. -/
def IsFinitePhController {nc : ℕ}
    (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ)
    (Hc : (Fin nc → ℝ) → ℝ) (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)) : Prop :=
  (∀ xc, (Jc xc)ᵀ = -(Jc xc)) ∧
  (∀ xc, (Rc xc).PosSemidef) ∧
  (∀ xc, HasFDerivAt Hc (Dynamics.dotProductCLM (gradHc xc)) xc)

/-- Characterization of `IsFinitePhController`. -/
@[simp] theorem isFinitePhController_iff {nc : ℕ}
    (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ)
    (Hc : (Fin nc → ℝ) → ℝ) (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)) :
    IsFinitePhController Jc Rc Hc gradHc ↔
      (∀ xc, (Jc xc)ᵀ = -(Jc xc)) ∧
      (∀ xc, (Rc xc).PosSemidef) ∧
      (∀ xc, HasFDerivAt Hc (Dynamics.dotProductCLM (gradHc xc)) xc) := by rfl

/-- Constant-matrix `Dynamics.IsPortHamiltonian` systems satisfy `IsFinitePhController`. -/
theorem isFinitePhController_of_dynamics {nc : ℕ} {Jc Rc : Matrix (Fin nc) (Fin nc) ℝ}
    {Hc : (Fin nc → ℝ) → ℝ} {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)}
    (h : Dynamics.IsPortHamiltonian Jc Rc Hc gradHc) :
    IsFinitePhController (fun _ ↦ Jc) (fun _ ↦ Rc) Hc gradHc := by
  rw [Dynamics.isPortHamiltonian_iff] at h
  exact (isFinitePhController_iff ..).mpr ⟨fun _ ↦ h.1, fun _ ↦ h.2.1, h.2.2.1⟩

/-- Trajectory predicate for a finite-dimensional port-Hamiltonian controller (Eq. (17))
on time set `s`. -/
def IsControllerTrajectoryOn {m nc : ℕ}
    (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ)
    (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ))
    (xc : ℝ → Fin nc → ℝ) (uc : ℝ → Fin m → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt xc
      (Dynamics.phVectorField (Jc (xc t)) (Rc (xc t)) (Gc (xc t)) gradHc (xc t) (uc t)) t

/-- Characterization of `IsControllerTrajectoryOn`. -/
@[simp] theorem isControllerTrajectoryOn_iff {m nc : ℕ}
    (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ)
    (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ))
    (xc : ℝ → Fin nc → ℝ) (uc : ℝ → Fin m → ℝ) (s : Set ℝ) :
    IsControllerTrajectoryOn Jc Rc Gc gradHc xc uc s ↔
      ∀ t ∈ s,
        HasDerivAt xc
          (Dynamics.phVectorField (Jc (xc t)) (Rc (xc t)) (Gc (xc t)) gradHc (xc t) (uc t))
          t := by rfl

/-- Pointwise `HasDerivAt` extracted from `IsControllerTrajectoryOn`. -/
theorem IsControllerTrajectoryOn.hasDerivAt {m nc : ℕ}
    {Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
    {Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ}
    {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)}
    {xc : ℝ → Fin nc → ℝ} {uc : ℝ → Fin m → ℝ} {s : Set ℝ}
    (h : IsControllerTrajectoryOn Jc Rc Gc gradHc xc uc s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt xc
      (Dynamics.phVectorField (Jc (xc t)) (Rc (xc t)) (Gc (xc t)) gradHc (xc t) (uc t)) t :=
  (isControllerTrajectoryOn_iff ..).mp h t ht

/-- Pointwise `deriv` formula extracted from `IsControllerTrajectoryOn`. -/
theorem IsControllerTrajectoryOn.deriv_eq {m nc : ℕ}
    {Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
    {Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ}
    {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)}
    {xc : ℝ → Fin nc → ℝ} {uc : ℝ → Fin m → ℝ} {s : Set ℝ}
    (h : IsControllerTrajectoryOn Jc Rc Gc gradHc xc uc s) {t : ℝ} (ht : t ∈ s) :
    deriv xc t =
      Dynamics.phVectorField (Jc (xc t)) (Rc (xc t)) (Gc (xc t)) gradHc (xc t) (uc t) :=
  (h.hasDerivAt ht).deriv

/-- Constant-matrix `Dynamics.IsPortHamiltonianTrajectoryOn` lifts to
`IsControllerTrajectoryOn`. -/
theorem isControllerTrajectoryOn_of_dynamics {m nc : ℕ}
    {Jc Rc : Matrix (Fin nc) (Fin nc) ℝ} {Gc : Matrix (Fin nc) (Fin m) ℝ}
    {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)} {xc : ℝ → Fin nc → ℝ} {uc : ℝ → Fin m → ℝ}
    {s : Set ℝ}
    (h : Dynamics.IsPortHamiltonianTrajectoryOn Jc Rc Gc gradHc xc uc s) :
    IsControllerTrajectoryOn (fun _ ↦ Jc) (fun _ ↦ Rc) (fun _ ↦ Gc) gradHc xc uc s := by
  rw [Dynamics.isPortHamiltonianTrajectoryOn_iff] at h
  exact (isControllerTrajectoryOn_iff ..).mpr h

/-- Time derivative of the controller Hamiltonian `Hc (xc t)` along a trajectory of Eq. (17). -/
theorem hasDerivAt_controllerHamiltonian {m nc : ℕ}
    {Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
    {Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ}
    {Hc : (Fin nc → ℝ) → ℝ} {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)}
    {xc : ℝ → Fin nc → ℝ} {uc : ℝ → Fin m → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hCtrl : IsFinitePhController Jc Rc Hc gradHc)
    (htraj : IsControllerTrajectoryOn Jc Rc Gc gradHc xc uc s) (ht₀ : t₀ ∈ s) :
    HasDerivAt (fun t ↦ Hc (xc t))
      (Dynamics.phOutput (Gc (xc t₀)) gradHc (xc t₀) ⬝ᵥ uc t₀ -
        gradHc (xc t₀) ⬝ᵥ Rc (xc t₀) *ᵥ gradHc (xc t₀)) t₀ := by
  obtain ⟨hJ, _, hH⟩ := (isFinitePhController_iff ..).mp hCtrl
  have hd := Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM
    (htraj.hasDerivAt ht₀) (hH (xc t₀))
  rwa [Dynamics.dotProduct_gradH_phVectorField
    (hJ (xc t₀)) (Gc (xc t₀)) gradHc (xc t₀) (uc t₀)] at hd

/-! ### 2. Power-conserving infinite-finite interconnection (Eqs. (18)–(19)) -/

/-- Spatially integrated distributed plant output `∫ z in a..b, y(z)` (Eq. (18)). -/
noncomputable def integratedPlantOutput {m n : ℕ}
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (a b : ℝ) : Fin m → ℝ :=
  fun ξ ↦ ∫ z in a..b, pdePhOutput G H q z ξ

/-- Definitional expansion of `integratedPlantOutput`. -/
theorem integratedPlantOutput_def {m n : ℕ}
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (a b : ℝ) :
    integratedPlantOutput G H q a b = fun ξ ↦ ∫ z in a..b, pdePhOutput G H q z ξ := by rfl

/-- Coordinatewise formula for `integratedPlantOutput`. -/
@[simp] theorem integratedPlantOutput_apply {m n : ℕ}
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (a b : ℝ) (ξ : Fin m) :
    integratedPlantOutput G H q a b ξ = ∫ z in a..b, pdePhOutput G H q z ξ := by rfl

/-- Coupled controller input `u_c = K *ᵥ ∫ z in a..b, y(z)` (Eq. (19a)). -/
noncomputable def coupledControllerInput {m n : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (a b : ℝ) : Fin m → ℝ :=
  K *ᵥ integratedPlantOutput G H q a b

/-- Definitional expansion of `coupledControllerInput`. -/
theorem coupledControllerInput_def {m n : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (a b : ℝ) :
    coupledControllerInput K G H q a b = K *ᵥ integratedPlantOutput G H q a b := by rfl

/-- Coordinatewise formula for `coupledControllerInput`. -/
@[simp] theorem coupledControllerInput_apply {m n : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (a b : ℝ) (ξ : Fin m) :
    coupledControllerInput K G H q a b ξ =
      ∑ η : Fin m, K ξ η * integratedPlantOutput G H q a b η := by
  simp [coupledControllerInput_def, Matrix.mulVec_apply_eq_sum]

/-- Coupled plant input `u = -(K *ᵥ y_c)` (Eq. (19b)). -/
def coupledPlantInput {m nc : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (Gc : Matrix (Fin nc) (Fin m) ℝ) (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ))
    (xc : Fin nc → ℝ) : Fin m → ℝ :=
  -(K *ᵥ Dynamics.phOutput Gc gradHc xc)

/-- Definitional expansion of `coupledPlantInput`. -/
theorem coupledPlantInput_def {m nc : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (Gc : Matrix (Fin nc) (Fin m) ℝ) (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ))
    (xc : Fin nc → ℝ) :
    coupledPlantInput K Gc gradHc xc = -(K *ᵥ Dynamics.phOutput Gc gradHc xc) := by rfl

/-- Coordinatewise formula for `coupledPlantInput`. -/
@[simp] theorem coupledPlantInput_apply {m nc : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (Gc : Matrix (Fin nc) (Fin m) ℝ) (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ))
    (xc : Fin nc → ℝ) (ξ : Fin m) :
    coupledPlantInput K Gc gradHc xc ξ =
      -(∑ η : Fin m, K ξ η * Dynamics.phOutput Gc gradHc xc η) := by
  simp [coupledPlantInput_def, Matrix.mulVec_apply_eq_sum]

/-- Algebraic expansion of the coupling power sum `(-(K *ᵥ yc)) ⬝ᵥ Y + (K *ᵥ Y) ⬝ᵥ yc`. -/
theorem coupling_power_sum_eq {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (Y yc : Fin m → ℝ) :
    (-(K *ᵥ yc)) ⬝ᵥ Y + (K *ᵥ Y) ⬝ᵥ yc = yc ⬝ᵥ (K - Kᵀ) *ᵥ Y := by
  have h1 : (K *ᵥ yc) ⬝ᵥ Y = yc ⬝ᵥ Kᵀ *ᵥ Y := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [neg_dotProduct, h1, dotProduct_comm (K *ᵥ Y) yc, Matrix.sub_mulVec, dotProduct_sub]
  ring

/-- The interconnection (Eq. (19)) is universally power-conserving (Eq. (18)) if and only if
`K` is symmetric (`Kᵀ = K`). -/
theorem coupling_power_conserving_iff_isSymm {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) :
    (∀ Y yc : Fin m → ℝ, (-(K *ᵥ yc)) ⬝ᵥ Y + (K *ᵥ Y) ⬝ᵥ yc = 0) ↔ Kᵀ = K := by
  constructor
  · intro h
    ext i j
    have hij := h (Pi.single j 1) (Pi.single i 1)
    rw [coupling_power_sum_eq] at hij
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Matrix.sub_apply, Pi.single_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hij
    exact (sub_eq_zero.mp hij).symm
  · intro hK Y yc
    rw [coupling_power_sum_eq, hK, sub_self, Matrix.zero_mulVec, dotProduct_zero]

/-- Power-conserving interconnection identity (Eq. (18)) under Eq. (19) when `Kᵀ = K`. -/
theorem coupling_power_conserving {m n nc : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : Kᵀ = K)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ) (H : Jet2Space n → ℝ)
    (q : ℝ → Fin n → ℝ) (a b : ℝ)
    (Gc : Matrix (Fin nc) (Fin m) ℝ) (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ))
    (xc : Fin nc → ℝ) :
    coupledPlantInput K Gc gradHc xc ⬝ᵥ integratedPlantOutput G H q a b +
      coupledControllerInput K G H q a b ⬝ᵥ Dynamics.phOutput Gc gradHc xc = 0 := by
  rw [coupledPlantInput_def, coupledControllerInput_def, coupling_power_sum_eq, hK, sub_self,
    Matrix.zero_mulVec, dotProduct_zero]

/-- Scalar `1 × 1` coupling matrices satisfy `Kᵀ = K` automatically. -/
theorem matrix_fin_one_transpose_eq_self (K : Matrix (Fin 1) (Fin 1) ℝ) : Kᵀ = K := by
  ext i j; fin_cases i; fin_cases j; rfl

/-! ### 3. Closed-loop PDE-ODE system, energy balance, and Lyapunov non-increase -/

/-- Closed-loop Hamiltonian `H_cl = ∫ z in a..b, H + Hc` (Section 4.1). -/
noncomputable def closedLoopHamiltonian {n nc : ℕ}
    (H : Jet2Space n → ℝ) (Hc : (Fin nc → ℝ) → ℝ)
    (q : ℝ → Fin n → ℝ) (xc : Fin nc → ℝ) (a b : ℝ) : ℝ :=
  hamiltonianFunctional H q a b + Hc xc

/-- Definitional expansion of `closedLoopHamiltonian`. -/
theorem closedLoopHamiltonian_def {n nc : ℕ}
    (H : Jet2Space n → ℝ) (Hc : (Fin nc → ℝ) → ℝ)
    (q : ℝ → Fin n → ℝ) (xc : Fin nc → ℝ) (a b : ℝ) :
    closedLoopHamiltonian H Hc q xc a b = hamiltonianFunctional H q a b + Hc xc := by rfl

/-- Trajectory predicate for the closed-loop PDE-ODE system obtained by coupling the plant and
controller via Eq. (19) on time set `I_t` and spatial set `I_z`. -/
def IsClosedLoopTrajectoryOn {m n nc : ℕ}
    (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ) (H : Jet2Space n → ℝ)
    (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ)
    (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ))
    (K : Matrix (Fin m) (Fin m) ℝ)
    (x : ℝ → ℝ → Fin n → ℝ) (xc : ℝ → Fin nc → ℝ)
    (a b : ℝ) (I_t I_z : Set ℝ) : Prop :=
  IsPdePhTrajectoryOn J R G H x
      (fun t ↦ coupledPlantInput K (Gc (xc t)) gradHc (xc t)) I_t I_z ∧
    IsControllerTrajectoryOn Jc Rc Gc gradHc xc
      (fun t ↦ coupledControllerInput K G H (x t) a b) I_t

/-- Characterization of `IsClosedLoopTrajectoryOn`. -/
@[simp] theorem isClosedLoopTrajectoryOn_iff {m n nc : ℕ}
    (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ) (H : Jet2Space n → ℝ)
    (Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ)
    (Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ)
    (gradHc : (Fin nc → ℝ) → (Fin nc → ℝ))
    (K : Matrix (Fin m) (Fin m) ℝ)
    (x : ℝ → ℝ → Fin n → ℝ) (xc : ℝ → Fin nc → ℝ)
    (a b : ℝ) (I_t I_z : Set ℝ) :
    IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z ↔
      IsPdePhTrajectoryOn J R G H x
          (fun t ↦ coupledPlantInput K (Gc (xc t)) gradHc (xc t)) I_t I_z ∧
        IsControllerTrajectoryOn Jc Rc Gc gradHc xc
          (fun t ↦ coupledControllerInput K G H (x t) a b) I_t := by rfl

/-- Exact closed-loop energy balance (Section 4.1): under skew-symmetric `J`, symmetric `K`,
a finite-dimensional pH controller, and zero boundary power exchange, the time derivative of
`closedLoopHamiltonian` equals the negative plant plus controller dissipation. -/
theorem hasDerivAt_closedLoopHamiltonian {m n nc : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ}
    {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ} {H : Jet2Space n → ℝ}
    {Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
    {Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ}
    {Hc : (Fin nc → ℝ) → ℝ} {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)}
    {K : Matrix (Fin m) (Fin m) ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {xc : ℝ → Fin nc → ℝ}
    {a b : ℝ} {I_t I_z : Set ℝ} {t₀ : ℝ}
    (hJ : IsSkewSymmOp J) (hCtrl : IsFinitePhController Jc Rc Hc gradHc) (hK : Kᵀ = K)
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hb : boundaryPower H x t₀ a b = 0)
    (hIntR : IntervalIntegrable
      (fun z ↦ variationalDeriv2 H (x t₀) z ⬝ᵥ
        R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) volume a b)
    (hIntY : ∀ ξ : Fin m, IntervalIntegrable (fun z ↦ pdePhOutput G H (x t₀) z ξ) volume a b) :
    HasDerivAt (fun t ↦ closedLoopHamiltonian H Hc (x t) (xc t) a b)
      (-(∫ z in a..b, variationalDeriv2 H (x t₀) z ⬝ᵥ
          R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) -
        gradHc (xc t₀) ⬝ᵥ Rc (xc t₀) *ᵥ gradHc (xc t₀)) t₀ := by
  obtain ⟨hplant, hctrl⟩ := (isClosedLoopTrajectoryOn_iff ..).mp hcl
  have hpde := hasDerivAt_hamiltonianFunctional_ph hJ hI_t hI_z ht₀ hab hIcc hH hx hplant hb
    hIntR hIntY
  have hode := hasDerivAt_controllerHamiltonian hCtrl hctrl ht₀
  have hsum : (fun t ↦ closedLoopHamiltonian H Hc (x t) (xc t) a b) =
      fun t ↦ hamiltonianFunctional H (x t) a b + Hc (xc t) :=
    funext fun t ↦ closedLoopHamiltonian_def H Hc (x t) (xc t) a b
  rw [hsum]
  refine (hpde.add hode).congr_deriv ?_
  have hcoup := coupling_power_conserving hK G H (x t₀) a b (Gc (xc t₀)) gradHc (xc t₀)
  rw [integratedPlantOutput_def, dotProduct_comm _ (Dynamics.phOutput _ _ _)] at hcoup
  linarith

/-- Continuity-based corollary of `hasDerivAt_closedLoopHamiltonian` assuming
`HasZeroBoundaryExchangeAt` and spatial continuity of `R ∘ jet4Eval` and `G ∘ jet4Eval`. -/
theorem hasDerivAt_closedLoopHamiltonian_of_continuousOn {m n nc : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ}
    {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ} {H : Jet2Space n → ℝ}
    {Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
    {Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ}
    {Hc : (Fin nc → ℝ) → ℝ} {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)}
    {K : Matrix (Fin m) (Fin m) ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {xc : ℝ → Fin nc → ℝ}
    {a b : ℝ} {I_t I_z : Set ℝ} {t₀ : ℝ}
    (hJ : IsSkewSymmOp J) (hCtrl : IsFinitePhController Jc Rc Hc gradHc) (hK : Kᵀ = K)
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hb : HasZeroBoundaryExchangeAt H x t₀ a b)
    (hR_cont : ContinuousOn (fun z ↦ R (jet4Eval (x t₀) z)) (Icc a b))
    (hG_cont : ContinuousOn (fun z ↦ G (jet4Eval (x t₀) z)) (Icc a b)) :
    HasDerivAt (fun t ↦ closedLoopHamiltonian H Hc (x t) (xc t) a b)
      (-(∫ z in a..b, variationalDeriv2 H (x t₀) z ⬝ᵥ
          R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) -
        gradHc (xc t₀) ⬝ᵥ Rc (xc t₀) *ᵥ gradHc (xc t₀)) t₀ := by
  obtain ⟨hplant, hctrl⟩ := (isClosedLoopTrajectoryOn_iff ..).mp hcl
  have hpde := hasDerivAt_hamiltonianFunctional_ph_of_continuousOn hJ hI_t hI_z ht₀ hab hIcc hH
    hx hplant hb hR_cont hG_cont
  have hode := hasDerivAt_controllerHamiltonian hCtrl hctrl ht₀
  have hsum : (fun t ↦ closedLoopHamiltonian H Hc (x t) (xc t) a b) =
      fun t ↦ hamiltonianFunctional H (x t) a b + Hc (xc t) :=
    funext fun t ↦ closedLoopHamiltonian_def H Hc (x t) (xc t) a b
  rw [hsum]
  refine (hpde.add hode).congr_deriv ?_
  have hcoup := coupling_power_conserving hK G H (x t₀) a b (Gc (xc t₀)) gradHc (xc t₀)
  rw [integratedPlantOutput_def, dotProduct_comm _ (Dynamics.phOutput _ _ _)] at hcoup
  linarith

private lemma closedLoop_rate_nonpos {n nc : ℕ}
    {R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ}
    {Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
    {Hc : (Fin nc → ℝ) → ℝ} {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)}
    (hR : IsPosSemidefOp R) (hCtrl : IsFinitePhController Jc Rc Hc gradHc)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (xc0 : Fin nc → ℝ) {a b : ℝ} (hab : a ≤ b) :
    -(∫ z in a..b, variationalDeriv2 H q z ⬝ᵥ R (jet4Eval q z) *ᵥ variationalDeriv2 H q z) -
      gradHc xc0 ⬝ᵥ Rc xc0 *ᵥ gradHc xc0 ≤ 0 := by
  have h1 : 0 ≤ ∫ z in a..b,
      variationalDeriv2 H q z ⬝ᵥ R (jet4Eval q z) *ᵥ variationalDeriv2 H q z :=
    intervalIntegral.integral_nonneg hab fun z _ ↦ posSemidefOp_dotProduct_mulVec_nonneg hR _ _
  have h2 : 0 ≤ gradHc xc0 ⬝ᵥ Rc xc0 *ᵥ gradHc xc0 := by
    have hRc := ((isFinitePhController_iff ..).mp hCtrl).2.1 xc0
    simpa only [star_trivial] using hRc.dotProduct_mulVec_nonneg (gradHc xc0)
  linarith

/-- Non-positivity of the time derivative of `closedLoopHamiltonian` (Remark 2). -/
theorem deriv_closedLoopHamiltonian_nonpos {m n nc : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ}
    {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ} {H : Jet2Space n → ℝ}
    {Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
    {Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ}
    {Hc : (Fin nc → ℝ) → ℝ} {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)}
    {K : Matrix (Fin m) (Fin m) ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {xc : ℝ → Fin nc → ℝ}
    {a b : ℝ} {I_t I_z : Set ℝ} {t₀ : ℝ}
    (hJ : IsSkewSymmOp J) (hR : IsPosSemidefOp R)
    (hCtrl : IsFinitePhController Jc Rc Hc gradHc) (hK : Kᵀ = K)
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hb : boundaryPower H x t₀ a b = 0)
    (hIntR : IntervalIntegrable
      (fun z ↦ variationalDeriv2 H (x t₀) z ⬝ᵥ
        R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) volume a b)
    (hIntY : ∀ ξ : Fin m, IntervalIntegrable (fun z ↦ pdePhOutput G H (x t₀) z ξ) volume a b) :
    deriv (fun t ↦ closedLoopHamiltonian H Hc (x t) (xc t) a b) t₀ ≤ 0 := by
  have hd := hasDerivAt_closedLoopHamiltonian hJ hCtrl hK hI_t hI_z ht₀ hab hIcc hH hx hcl hb
    hIntR hIntY
  rw [hd.deriv]
  exact closedLoop_rate_nonpos hR hCtrl H (x t₀) (xc t₀) hab

/-- Continuity-based non-positivity of the closed-loop Hamiltonian derivative
(Remark 2). -/
theorem deriv_closedLoopHamiltonian_nonpos_of_continuousOn {m n nc : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ}
    {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ} {H : Jet2Space n → ℝ}
    {Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
    {Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ}
    {Hc : (Fin nc → ℝ) → ℝ} {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)}
    {K : Matrix (Fin m) (Fin m) ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {xc : ℝ → Fin nc → ℝ}
    {a b : ℝ} {I_t I_z : Set ℝ} {t₀ : ℝ}
    (hJ : IsSkewSymmOp J) (hR : IsPosSemidefOp R)
    (hCtrl : IsFinitePhController Jc Rc Hc gradHc) (hK : Kᵀ = K)
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hb : HasZeroBoundaryExchangeAt H x t₀ a b)
    (hR_cont : ContinuousOn (fun z ↦ R (jet4Eval (x t₀) z)) (Icc a b))
    (hG_cont : ContinuousOn (fun z ↦ G (jet4Eval (x t₀) z)) (Icc a b)) :
    deriv (fun t ↦ closedLoopHamiltonian H Hc (x t) (xc t) a b) t₀ ≤ 0 := by
  have hd := hasDerivAt_closedLoopHamiltonian_of_continuousOn hJ hCtrl hK hI_t hI_z ht₀ hab hIcc
    hH hx hcl hb hR_cont hG_cont
  rw [hd.deriv]
  exact closedLoop_rate_nonpos hR hCtrl H (x t₀) (xc t₀) hab

/-- Lyapunov non-increase of `closedLoopHamiltonian` along `[t₁, t₂] ⊆ I_t` (Remark 2). -/
theorem closedLoopHamiltonian_antitoneOn {m n nc : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ}
    {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ} {H : Jet2Space n → ℝ}
    {Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
    {Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ}
    {Hc : (Fin nc → ℝ) → ℝ} {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)}
    {K : Matrix (Fin m) (Fin m) ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {xc : ℝ → Fin nc → ℝ}
    {a b : ℝ} {I_t I_z : Set ℝ} {t₁ t₂ : ℝ}
    (hJ : IsSkewSymmOp J) (hR : IsPosSemidefOp R)
    (hCtrl : IsFinitePhController Jc Rc Hc gradHc) (hK : Kᵀ = K)
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z)
    (ht_sub : Icc t₁ t₂ ⊆ I_t) (ht₁₂ : t₁ ≤ t₂) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hb : ∀ t ∈ Icc t₁ t₂, boundaryPower H x t a b = 0)
    (hIntR : ∀ t ∈ Icc t₁ t₂, IntervalIntegrable
      (fun z ↦ variationalDeriv2 H (x t) z ⬝ᵥ
        R (jet4Eval (x t) z) *ᵥ variationalDeriv2 H (x t) z) volume a b)
    (hIntY : ∀ t ∈ Icc t₁ t₂, ∀ ξ : Fin m,
      IntervalIntegrable (fun z ↦ pdePhOutput G H (x t) z ξ) volume a b) :
    closedLoopHamiltonian H Hc (x t₂) (xc t₂) a b ≤
      closedLoopHamiltonian H Hc (x t₁) (xc t₁) a b := by
  have hd : ∀ t ∈ Icc t₁ t₂, HasDerivAt (fun τ ↦ closedLoopHamiltonian H Hc (x τ) (xc τ) a b)
      (-(∫ z in a..b, variationalDeriv2 H (x t) z ⬝ᵥ
          R (jet4Eval (x t) z) *ᵥ variationalDeriv2 H (x t) z) -
        gradHc (xc t) ⬝ᵥ Rc (xc t) *ᵥ gradHc (xc t)) t := fun t ht ↦
    hasDerivAt_closedLoopHamiltonian hJ hCtrl hK hI_t hI_z (ht_sub ht) hab hIcc hH hx hcl
      (hb t ht) (hIntR t ht) (hIntY t ht)
  have hant : AntitoneOn (fun t ↦ closedLoopHamiltonian H Hc (x t) (xc t) a b) (Icc t₁ t₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [(hd t (interior_subset ht)).deriv]
    exact closedLoop_rate_nonpos hR hCtrl H (x t) (xc t) hab
  exact hant (left_mem_Icc.mpr ht₁₂) (right_mem_Icc.mpr ht₁₂) ht₁₂

/-- Positivity of `closedLoopHamiltonian` when the plant Hamiltonian is positive and the
controller Hamiltonian is nonnegative (Remark 2). -/
theorem closedLoopHamiltonian_pos_of_pos {n nc : ℕ}
    {H : Jet2Space n → ℝ} {Hc : (Fin nc → ℝ) → ℝ}
    {q : ℝ → Fin n → ℝ} {xc : Fin nc → ℝ} {a b : ℝ}
    (hp : 0 < hamiltonianFunctional H q a b) (hc : 0 ≤ Hc xc) :
    0 < closedLoopHamiltonian H Hc q xc a b := by
  rw [closedLoopHamiltonian_def]
  linarith

/-- Positivity of `closedLoopHamiltonian` when the plant Hamiltonian is nonnegative and the
controller Hamiltonian is positive (Remark 2). -/
theorem closedLoopHamiltonian_pos_of_nonneg_pos {n nc : ℕ}
    {H : Jet2Space n → ℝ} {Hc : (Fin nc → ℝ) → ℝ}
    {q : ℝ → Fin n → ℝ} {xc : Fin nc → ℝ} {a b : ℝ}
    (hp : 0 ≤ hamiltonianFunctional H q a b) (hc : 0 < Hc xc) :
    0 < closedLoopHamiltonian H Hc q xc a b := by
  rw [closedLoopHamiltonian_def]
  linarith

/-! ### 4. Non-vacuity witness on `[0, 1]` with strict closed-loop energy decay -/

/-- Witness controller skew-symmetric interconnection `Jc = 0` (`nc = 1`). -/
def beamCtrlJ (_ : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Definitional expansion of `beamCtrlJ`. -/
theorem beamCtrlJ_def (xc : Fin 1 → ℝ) : beamCtrlJ xc = 0 := by rfl

/-- Witness controller positive-definite dissipation `Rc = !![(3 + π⁴) / 2]` (`nc = 1`). -/
noncomputable def beamCtrlR (_ : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  !![(3 + Real.pi ^ 4) / 2]

/-- Definitional expansion of `beamCtrlR`. -/
theorem beamCtrlR_def (xc : Fin 1 → ℝ) : beamCtrlR xc = !![(3 + Real.pi ^ 4) / 2] := by rfl

/-- Witness controller input map `Gc = !![-(1 + π⁴)]`. -/
noncomputable def beamCtrlG (_ : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  !![-(1 + Real.pi ^ 4)]

/-- Definitional expansion of `beamCtrlG`. -/
theorem beamCtrlG_def (xc : Fin 1 → ℝ) : beamCtrlG xc = !![-(1 + Real.pi ^ 4)] := by rfl

/-- Witness controller Hamiltonian `Hc(xc) = ½ (xc 0)²`. -/
noncomputable def beamCtrlH (xc : Fin 1 → ℝ) : ℝ := (1 / 2 : ℝ) * (xc 0) ^ 2

/-- Definitional expansion of `beamCtrlH`. -/
theorem beamCtrlH_def (xc : Fin 1 → ℝ) : beamCtrlH xc = (1 / 2 : ℝ) * (xc 0) ^ 2 := by rfl

/-- Witness controller Hamiltonian gradient `gradHc(xc) = xc`. -/
def beamCtrlGradH (xc : Fin 1 → ℝ) : Fin 1 → ℝ := xc

/-- Definitional expansion of `beamCtrlGradH`. -/
theorem beamCtrlGradH_def (xc : Fin 1 → ℝ) : beamCtrlGradH xc = xc := by rfl

/-- Witness controller trajectory `xc(t) = ![e^{-t}]`. -/
noncomputable def beamCtrlState (t : ℝ) : Fin 1 → ℝ := fun _ ↦ Real.exp (-t)

/-- Definitional expansion of `beamCtrlState`. -/
theorem beamCtrlState_def (t : ℝ) : beamCtrlState t = fun _ ↦ Real.exp (-t) := by rfl

private lemma beamSine_integratedOutput_eq (t₀ : ℝ) :
    integratedPlantOutput beamSineG beamSineHamiltonian (beamSineState t₀) 0 1 =
      fun _ ↦ -(1 / 2 : ℝ) * Real.exp (-t₀) := by
  have hw := (nonvacuity_pdePhSystem_witness t₀).2.2.2.2.2.2.2.2
  have hR0 : (∫ z in (0 : ℝ)..1, variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z ⬝ᵥ
      beamSineR (jet4Eval (beamSineState t₀) z) *ᵥ
        variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z) = 0 := by
    simp [beamSineR_def]
  rw [hR0, neg_zero, zero_add, dotProduct, Fin.sum_univ_one, beamSineInput_def] at hw
  have hpos : (1 + Real.pi ^ 4) * Real.exp (-t₀) ≠ 0 := by positivity
  have hexp : Real.exp (-2 * t₀) = Real.exp (-t₀) * Real.exp (-t₀) := by
    rw [← Real.exp_add]; ring_nf
  have hval :
      (∫ z in (0 : ℝ)..1, pdePhOutput beamSineG beamSineHamiltonian (beamSineState t₀) z 0) =
        -(1 / 2 : ℝ) * Real.exp (-t₀) := by
    apply mul_left_cancel₀ hpos
    rw [hw, hexp]; ring
  ext ξ; fin_cases ξ; exact hval

private lemma beamCtrl_isFinitePhController :
    IsFinitePhController beamCtrlJ beamCtrlR beamCtrlH beamCtrlGradH := by
  have hJ : (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = -0 := by simp
  have hR : (!![(3 + Real.pi ^ 4) / 2] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i; fin_cases j; simp) fun v ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_fin_one]
    have hnonneg : 0 ≤ (3 + Real.pi ^ 4) / 2 := by positivity
    calc 0 ≤ (v 0 * v 0) * ((3 + Real.pi ^ 4) / 2) := mul_nonneg (mul_self_nonneg _) hnonneg
      _ = v 0 * (((3 + Real.pi ^ 4) / 2) * v 0) := by ring
  have hH : ∀ xc : Fin 1 → ℝ,
      HasFDerivAt beamCtrlH (Dynamics.dotProductCLM (beamCtrlGradH xc)) xc := fun xc ↦ by
    have hq := Dynamics.hasFDerivAt_quadraticForm
      (Q := (1 : Matrix (Fin 1) (Fin 1) ℝ)) transpose_one xc
    have hfun : (fun y : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y)) =
        beamCtrlH := funext fun y ↦ by
      simp [beamCtrlH_def, dotProduct, sq]
    rw [hfun, one_mulVec] at hq
    exact hq
  exact (isFinitePhController_iff ..).mpr ⟨fun _ ↦ hJ, fun _ ↦ hR, hH⟩

/-- Concrete closed-loop PDE-ODE non-vacuity witness pairing the `[0, 1]` sine-mode beam plant
(`n = 2, m = 1`) with a one-state dissipative port-Hamiltonian controller (`nc = 1`) and
`K = !![1]`, verifying `IsClosedLoopTrajectoryOn`, positivity, exact closed-loop power balance,
strictly negative energy derivative, and strict decay on `t₁ < t₂`. -/
theorem nonvacuity_closedLoop_witness (t₀ t₁ t₂ : ℝ) :
    let K : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    IsSkewSymmOp beamSineJ ∧
    IsPosSemidefOp beamSineR ∧
    IsFinitePhController beamCtrlJ beamCtrlR beamCtrlH beamCtrlGradH ∧
    Kᵀ = K ∧
    IsClosedLoopTrajectoryOn beamSineJ beamSineR beamSineG beamSineHamiltonian
      beamCtrlJ beamCtrlR beamCtrlG beamCtrlGradH K beamSineState beamCtrlState 0 1 univ univ ∧
    HasZeroBoundaryExchangeAt beamSineHamiltonian beamSineState t₀ 0 1 ∧
    closedLoopHamiltonian beamSineHamiltonian beamCtrlH
        (beamSineState t₀) (beamCtrlState t₀) 0 1 =
      ((3 + Real.pi ^ 4) / 4) * Real.exp (-2 * t₀) ∧
    0 < closedLoopHamiltonian beamSineHamiltonian beamCtrlH
        (beamSineState t₀) (beamCtrlState t₀) 0 1 ∧
    HasDerivAt
      (fun t ↦ closedLoopHamiltonian beamSineHamiltonian beamCtrlH
        (beamSineState t) (beamCtrlState t) 0 1)
      (-((3 + Real.pi ^ 4) / 2) * Real.exp (-2 * t₀)) t₀ ∧
    deriv (fun t ↦ closedLoopHamiltonian beamSineHamiltonian beamCtrlH
        (beamSineState t) (beamCtrlState t) 0 1) t₀ < 0 ∧
    (t₁ < t₂ →
      closedLoopHamiltonian beamSineHamiltonian beamCtrlH
          (beamSineState t₂) (beamCtrlState t₂) 0 1 <
        closedLoopHamiltonian beamSineHamiltonian beamCtrlH
          (beamSineState t₁) (beamCtrlState t₁) 0 1) := by
  intro K
  have hw := nonvacuity_pdePhSystem_witness t₀
  have hK : Kᵀ = K := matrix_fin_one_transpose_eq_self K
  have hplant_in : ∀ t : ℝ,
      coupledPlantInput K (beamCtrlG (beamCtrlState t)) beamCtrlGradH (beamCtrlState t) =
        beamSineInput t := fun t ↦ by
    ext ξ; fin_cases ξ
    simp [coupledPlantInput_apply, Dynamics.phOutput_def, beamCtrlG_def, beamCtrlGradH_def,
      beamCtrlState_def, beamSineInput_def, K, Matrix.mulVec_apply_eq_sum]
    ring
  have hplant : IsPdePhTrajectoryOn beamSineJ beamSineR beamSineG beamSineHamiltonian
      beamSineState
      (fun t ↦ coupledPlantInput K (beamCtrlG (beamCtrlState t)) beamCtrlGradH (beamCtrlState t))
      univ univ :=
    (isPdePhTrajectoryOn_iff ..).mpr fun t _ z _ ↦ by
      rw [hplant_in t]
      exact hw.2.2.2.2.1.hasDerivAt (mem_univ t) (mem_univ z)
  have hctrl : IsControllerTrajectoryOn beamCtrlJ beamCtrlR beamCtrlG beamCtrlGradH beamCtrlState
      (fun t ↦ coupledControllerInput K beamSineG beamSineHamiltonian (beamSineState t) 0 1)
      univ := by
    refine (isControllerTrajectoryOn_iff ..).mpr fun t _ ↦ ?_
    have hd : HasDerivAt beamCtrlState (fun _ ↦ -Real.exp (-t)) t := by
      rw [hasDerivAt_pi]
      intro i
      simp only [beamCtrlState_def]
      have hi := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      simpa only [Function.comp_def, id_eq, mul_neg, mul_one, neg_mul] using hi
    refine hd.congr_deriv ?_
    ext i; fin_cases i
    simp [Dynamics.phVectorField_def, coupledControllerInput_def, beamCtrlJ_def, beamCtrlR_def,
      beamCtrlG_def, beamCtrlGradH_def, beamCtrlState_def, beamSine_integratedOutput_eq t, K]
    ring
  have hcl : IsClosedLoopTrajectoryOn beamSineJ beamSineR beamSineG beamSineHamiltonian
      beamCtrlJ beamCtrlR beamCtrlG beamCtrlGradH K beamSineState beamCtrlState 0 1 univ univ :=
    (isClosedLoopTrajectoryOn_iff ..).mpr ⟨hplant, hctrl⟩
  have hcl_val : ∀ t : ℝ,
      closedLoopHamiltonian beamSineHamiltonian beamCtrlH
          (beamSineState t) (beamCtrlState t) 0 1 =
        ((3 + Real.pi ^ 4) / 4) * Real.exp (-2 * t) := fun t ↦ by
    have hwt := (nonvacuity_pdePhSystem_witness t).2.2.2.2.2.2.1
    have hexp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [closedLoopHamiltonian_def, hwt, beamCtrlH_def, beamCtrlState_def, hexp]
    ring
  have hG_cont : ContinuousOn
      (fun z ↦ beamSineG (jet4Eval (beamSineState t₀) z)) (Icc 0 1) := by
    refine (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_).continuousOn
    fin_cases i <;> fin_cases j <;> simp only [beamSineG_def, jet4Eval_fst, Matrix.of_apply]
    · exact continuous_const
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hd_cl := hasDerivAt_closedLoopHamiltonian_of_continuousOn hw.1
    beamCtrl_isFinitePhController hK isOpen_univ isOpen_univ (mem_univ t₀) zero_le_one
    (subset_univ _) hw.2.2.1 hw.2.2.2.1.contDiffOn hcl hw.2.2.2.2.2.1
    (by simp only [beamSineR_def]; exact continuousOn_const) hG_cont
  have hd_val : HasDerivAt
      (fun t ↦ closedLoopHamiltonian beamSineHamiltonian beamCtrlH
        (beamSineState t) (beamCtrlState t) 0 1)
      (-((3 + Real.pi ^ 4) / 2) * Real.exp (-2 * t₀)) t₀ := by
    refine hd_cl.congr_deriv ?_
    have hR0 : (∫ z in (0 : ℝ)..1, variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z ⬝ᵥ
        beamSineR (jet4Eval (beamSineState t₀) z) *ᵥ
          variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z) = 0 := by
      simp [beamSineR_def]
    have hexp : Real.exp (-t₀) * Real.exp (-t₀) = Real.exp (-2 * t₀) := by
      rw [← Real.exp_add]; ring_nf
    rw [hR0, neg_zero, zero_sub, dotProduct, Fin.sum_univ_one, beamCtrlGradH_def, beamCtrlR_def,
      beamCtrlState_def, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_one]
    simp only [Matrix.of_apply, Matrix.cons_val_fin_one]
    rw [← mul_assoc, mul_comm (Real.exp (-t₀)) ((3 + Real.pi ^ 4) / 2), mul_assoc, hexp]
    ring
  have hpos : 0 < closedLoopHamiltonian beamSineHamiltonian beamCtrlH
      (beamSineState t₀) (beamCtrlState t₀) 0 1 := by
    rw [hcl_val t₀]
    positivity
  have hneg_deriv : deriv (fun t ↦ closedLoopHamiltonian beamSineHamiltonian beamCtrlH
      (beamSineState t) (beamCtrlState t) 0 1) t₀ < 0 := by
    rw [hd_val.deriv]
    have hc : 0 < ((3 + Real.pi ^ 4) / 2) * Real.exp (-2 * t₀) := by positivity
    linarith
  have hstrict : t₁ < t₂ →
      closedLoopHamiltonian beamSineHamiltonian beamCtrlH
          (beamSineState t₂) (beamCtrlState t₂) 0 1 <
        closedLoopHamiltonian beamSineHamiltonian beamCtrlH
          (beamSineState t₁) (beamCtrlState t₁) 0 1 := fun h12 ↦ by
    rw [hcl_val t₁, hcl_val t₂]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by positivity)
  exact ⟨hw.1, hw.2.1, beamCtrl_isFinitePhController, hK, hcl, hw.2.2.2.2.2.1, hcl_val t₀,
    hpos, hd_val, hneg_deriv, hstrict⟩

end Papers.arxiv_1811_09672
