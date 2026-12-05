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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1811_09672.VariationalCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinite-Dimensional Port-Hamiltonian Systems on 1D Spatial Domains

Formalizes Section 3 (Eqs. (1)–(6)) of Malzer, Rams, and Schöberl (`arXiv:1811.09672v1`):
1D infinite-dimensional port-Hamiltonian PDE systems with second-order Hamiltonian density,
non-differential interconnection and dissipation operators `J, R`, in-domain input map `G`,
collocated distributed output `y`, distributed collocation duality, boundary power terms,
zero boundary power exchange, exact power-balance relations, passivity inequality, and a
non-vacuity witness on a second-order pH system.

## Main declarations

- `Papers.arxiv_1811_09672.IsSkewSymmOp`, `Papers.arxiv_1811_09672.IsPosSemidefOp`:
  skew-symmetry and positive semidefiniteness of the matrix operators `J, R` on `Jet4Space n`.
- `Papers.arxiv_1811_09672.pdePhRhs`, `Papers.arxiv_1811_09672.pdePhOutput`:
  port-Hamiltonian PDE vector field and collocated distributed output (Eqs. (1), (5)).
- `Papers.arxiv_1811_09672.distributed_collocation`:
  input-output collocation duality `(G u) ⬝ᵥ δH = u ⬝ᵥ y` (Eq. (2)).
- `Papers.arxiv_1811_09672.IsPdePhTrajectorySpatialOn`,
  `Papers.arxiv_1811_09672.IsPdePhTrajectoryOn`,
  `Papers.arxiv_1811_09672.boundaryPower`,
  `Papers.arxiv_1811_09672.HasZeroBoundaryExchangeAt`:
  trajectory predicates and boundary power exchange (Eqs. (3)–(4)).
- `Papers.arxiv_1811_09672.hasDerivAt_hamiltonianFunctional_ph_spatial`,
  `Papers.arxiv_1811_09672.hasDerivAt_hamiltonianFunctional_ph`,
  `Papers.arxiv_1811_09672.deriv_hamiltonianFunctional_ph_le_supply`:
  exact power-balance formulas (Eqs. (3), (6)) and dissipation/passivity inequality.
- `Papers.arxiv_1811_09672.nonvacuity_pdePhSystem_witness`:
  non-vacuity witness on a genuine non-zero 1D second-order pH system on `[0, 1]`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_1811_09672

/-! ### 1. Interconnection and dissipation operator predicates -/

/-- Skew-symmetry condition `Jᵀ = -J` on `Jet4Space n` for the interconnection operator `J`. -/
def IsSkewSymmOp {n : ℕ} (J : Jet4Space n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ p, (J p)ᵀ = -(J p)

@[simp] theorem isSkewSymmOp_iff {n : ℕ} (J : Jet4Space n → Matrix (Fin n) (Fin n) ℝ) :
    IsSkewSymmOp J ↔ ∀ p, (J p)ᵀ = -(J p) := by rfl

/-- A skew-symmetric operator `J` gives zero quadratic form `v ⬝ᵥ J p *ᵥ v = 0`. -/
theorem skewSymmOp_dotProduct_mulVec_eq_zero {n : ℕ}
    {J : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} (hJ : IsSkewSymmOp J)
    (p : Jet4Space n) (v : Fin n → ℝ) : v ⬝ᵥ (J p *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (J p *ᵥ v) = -(v ⬝ᵥ (J p *ᵥ v)) := by
    calc
      v ⬝ᵥ (J p *ᵥ v) = v ⬝ᵥ ((J p)ᵀ *ᵥ v) :=
        (Matrix.dotProduct_transpose_mulVec (J p) v v).symm
      _ = v ⬝ᵥ (-(J p) *ᵥ v) := by rw [(isSkewSymmOp_iff J).mp hJ p]
      _ = -(v ⬝ᵥ (J p *ᵥ v)) := by rw [Matrix.neg_mulVec, dotProduct_neg]
  linarith

/-- Symmetry and positive semidefiniteness `R(p) ≥ 0` on `Jet4Space n` for the dissipation
operator `R`. -/
def IsPosSemidefOp {n : ℕ} (R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ p, (R p).PosSemidef

@[simp] theorem isPosSemidefOp_iff {n : ℕ} (R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ) :
    IsPosSemidefOp R ↔ ∀ p, (R p).PosSemidef := by rfl

/-- A positive-semidefinite dissipation operator `R` satisfies `0 ≤ v ⬝ᵥ R p *ᵥ v`. -/
theorem posSemidefOp_dotProduct_mulVec_nonneg {n : ℕ}
    {R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} (hR : IsPosSemidefOp R)
    (p : Jet4Space n) (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ (R p *ᵥ v) := by
  have h := ((isPosSemidefOp_iff R).mp hR p).dotProduct_mulVec_nonneg v
  simpa only [star_trivial] using h

/-! ### 2. Port-Hamiltonian PDE vector field, collocated output, and duality -/

/-- Right-hand side `(J - R)(δH) + G u` of the 1D infinite-dimensional port-Hamiltonian PDE
with second-order Hamiltonian density `H` (Eqs. (1), (5)). -/
noncomputable def pdePhRhs {m n : ℕ}
    (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (u : Fin m → ℝ) (z : ℝ) : Fin n → ℝ :=
  (J (jet4Eval q z) - R (jet4Eval q z)) *ᵥ variationalDeriv2 H q z + G (jet4Eval q z) *ᵥ u

theorem pdePhRhs_def {m n : ℕ}
    (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (u : Fin m → ℝ) (z : ℝ) :
    pdePhRhs J R G H q u z =
      (J (jet4Eval q z) - R (jet4Eval q z)) *ᵥ variationalDeriv2 H q z +
        G (jet4Eval q z) *ᵥ u := by rfl

@[simp] theorem pdePhRhs_apply {m n : ℕ}
    (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (u : Fin m → ℝ) (z : ℝ) (α : Fin n) :
    pdePhRhs J R G H q u z α =
      (∑ β : Fin n, (J (jet4Eval q z) α β - R (jet4Eval q z) α β) *
        variationalDeriv2 H q z β) +
        ∑ ξ : Fin m, G (jet4Eval q z) α ξ * u ξ := by
  simp [pdePhRhs_def, Matrix.mulVec_apply_eq_sum, Matrix.sub_apply]

/-- Collocated distributed output `y = Gᵀ δH` of the port-Hamiltonian PDE (Eqs. (1), (5)). -/
noncomputable def pdePhOutput {m n : ℕ}
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (z : ℝ) : Fin m → ℝ :=
  (G (jet4Eval q z))ᵀ *ᵥ variationalDeriv2 H q z

theorem pdePhOutput_def {m n : ℕ}
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (z : ℝ) :
    pdePhOutput G H q z = (G (jet4Eval q z))ᵀ *ᵥ variationalDeriv2 H q z := by rfl

@[simp] theorem pdePhOutput_apply {m n : ℕ}
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (z : ℝ) (ξ : Fin m) :
    pdePhOutput G H q z ξ =
      ∑ β : Fin n, G (jet4Eval q z) β ξ * variationalDeriv2 H q z β := by
  simp [pdePhOutput_def, Matrix.mulVec_apply_eq_sum]

/-- Distributed collocation duality `(G u) ⬝ᵥ δH = u ⬝ᵥ (Gᵀ δH) = u ⬝ᵥ y` (Eq. (2)). -/
theorem distributed_collocation {m n : ℕ}
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (u : Fin m → ℝ) (z : ℝ) :
    (G (jet4Eval q z) *ᵥ u) ⬝ᵥ variationalDeriv2 H q z = u ⬝ᵥ pdePhOutput G H q z := by
  rw [pdePhOutput_def, dotProduct_comm,
    ← Matrix.dotProduct_transpose_mulVec (G (jet4Eval q z)) u (variationalDeriv2 H q z)]

/-- Instantaneous power pairing `pdePhRhs J R G H q u z ⬝ᵥ δH` when `J` is skew-symmetric. -/
theorem pdePhRhs_dot_variationalDeriv2 {m n : ℕ}
    {J : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} (hJ : IsSkewSymmOp J)
    (R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ) (u : Fin m → ℝ) (z : ℝ) :
    pdePhRhs J R G H q u z ⬝ᵥ variationalDeriv2 H q z =
      -(variationalDeriv2 H q z ⬝ᵥ R (jet4Eval q z) *ᵥ variationalDeriv2 H q z) +
        u ⬝ᵥ pdePhOutput G H q z := by
  rw [pdePhRhs_def, add_dotProduct, Matrix.sub_mulVec, sub_dotProduct,
    dotProduct_comm (J _ *ᵥ _) (variationalDeriv2 H q z),
    skewSymmOp_dotProduct_mulVec_eq_zero hJ, zero_sub,
    dotProduct_comm (R _ *ᵥ _) (variationalDeriv2 H q z),
    distributed_collocation]

/-! ### 3. Trajectory predicates and boundary power -/

/-- Trajectory predicate for a 1D port-Hamiltonian PDE with spatially varying input `u(t, z)` on
time set `s` and spatial set `I_z`. -/
def IsPdePhTrajectorySpatialOn {m n : ℕ} (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ) (H : Jet2Space n → ℝ)
    (x : ℝ → ℝ → Fin n → ℝ) (u : ℝ → ℝ → Fin m → ℝ) (s I_z : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ z ∈ I_z, HasDerivAt (fun τ ↦ x τ z) (pdePhRhs J R G H (x t) (u t z) z) t

@[simp] theorem isPdePhTrajectorySpatialOn_iff {m n : ℕ}
    (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ) (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (x : ℝ → ℝ → Fin n → ℝ) (u : ℝ → ℝ → Fin m → ℝ)
    (s I_z : Set ℝ) :
    IsPdePhTrajectorySpatialOn J R G H x u s I_z ↔
      ∀ t ∈ s, ∀ z ∈ I_z,
        HasDerivAt (fun τ ↦ x τ z) (pdePhRhs J R G H (x t) (u t z) z) t := by rfl

theorem IsPdePhTrajectorySpatialOn.hasDerivAt {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → ℝ → Fin m → ℝ} {s I_z : Set ℝ}
    (h : IsPdePhTrajectorySpatialOn J R G H x u s I_z) {t z : ℝ} (ht : t ∈ s) (hz : z ∈ I_z) :
    HasDerivAt (fun τ ↦ x τ z) (pdePhRhs J R G H (x t) (u t z) z) t :=
  (isPdePhTrajectorySpatialOn_iff ..).mp h t ht z hz

theorem IsPdePhTrajectorySpatialOn.deriv_eq {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → ℝ → Fin m → ℝ} {s I_z : Set ℝ}
    (h : IsPdePhTrajectorySpatialOn J R G H x u s I_z) {t z : ℝ} (ht : t ∈ s) (hz : z ∈ I_z) :
    deriv (fun τ ↦ x τ z) t = pdePhRhs J R G H (x t) (u t z) z :=
  (h.hasDerivAt ht hz).deriv

/-- Trajectory predicate for a 1D port-Hamiltonian PDE with lumped input `u(t)` acting
distributed over the spatial domain via `G`. -/
def IsPdePhTrajectoryOn {m n : ℕ} (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ)
    (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ) (H : Jet2Space n → ℝ)
    (x : ℝ → ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (s I_z : Set ℝ) : Prop :=
  IsPdePhTrajectorySpatialOn J R G H x (fun t _ ↦ u t) s I_z

@[simp] theorem isPdePhTrajectoryOn_iff {m n : ℕ}
    (J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ) (G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ)
    (H : Jet2Space n → ℝ) (x : ℝ → ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (s I_z : Set ℝ) :
    IsPdePhTrajectoryOn J R G H x u s I_z ↔
      ∀ t ∈ s, ∀ z ∈ I_z,
        HasDerivAt (fun τ ↦ x τ z) (pdePhRhs J R G H (x t) (u t) z) t := by rfl

theorem IsPdePhTrajectoryOn.spatial {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {s I_z : Set ℝ}
    (h : IsPdePhTrajectoryOn J R G H x u s I_z) :
    IsPdePhTrajectorySpatialOn J R G H x (fun t _ ↦ u t) s I_z := h

theorem IsPdePhTrajectoryOn.hasDerivAt {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {s I_z : Set ℝ}
    (h : IsPdePhTrajectoryOn J R G H x u s I_z) {t z : ℝ} (ht : t ∈ s) (hz : z ∈ I_z) :
    HasDerivAt (fun τ ↦ x τ z) (pdePhRhs J R G H (x t) (u t) z) t :=
  (isPdePhTrajectoryOn_iff ..).mp h t ht z hz

theorem IsPdePhTrajectoryOn.deriv_eq {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {s I_z : Set ℝ}
    (h : IsPdePhTrajectoryOn J R G H x u s I_z) {t z : ℝ} (ht : t ∈ s) (hz : z ∈ I_z) :
    deriv (fun τ ↦ x τ z) t = pdePhRhs J R G H (x t) (u t) z :=
  (h.hasDerivAt ht hz).deriv

/-- Boundary power contribution `(ẋ ⬝ᵥ δ^{∂,1} H + ẋ₁ ⬝ᵥ δ^{∂,2} H)|_a^b` on `[a, b]`
matching `hasDerivAt_hamiltonianFunctional` (Eqs. (3)–(4)). -/
noncomputable def boundaryPower {n : ℕ} (H : Jet2Space n → ℝ)
    (x : ℝ → ℝ → Fin n → ℝ) (t a b : ℝ) : ℝ :=
  (deriv (fun τ ↦ x τ b) t ⬝ᵥ boundaryOp1 H (x t) b +
    deriv (fun w ↦ deriv (fun τ ↦ x τ w) t) b ⬝ᵥ boundaryOp2 H (x t) b) -
   (deriv (fun τ ↦ x τ a) t ⬝ᵥ boundaryOp1 H (x t) a +
    deriv (fun w ↦ deriv (fun τ ↦ x τ w) t) a ⬝ᵥ boundaryOp2 H (x t) a)

theorem boundaryPower_def {n : ℕ} (H : Jet2Space n → ℝ)
    (x : ℝ → ℝ → Fin n → ℝ) (t a b : ℝ) :
    boundaryPower H x t a b =
      (deriv (fun τ ↦ x τ b) t ⬝ᵥ boundaryOp1 H (x t) b +
        deriv (fun w ↦ deriv (fun τ ↦ x τ w) t) b ⬝ᵥ boundaryOp2 H (x t) b) -
       (deriv (fun τ ↦ x τ a) t ⬝ᵥ boundaryOp1 H (x t) a +
        deriv (fun w ↦ deriv (fun τ ↦ x τ w) t) a ⬝ᵥ boundaryOp2 H (x t) a) := by rfl

/-- Zero boundary power exchange on `∂B = {a, b}`: both `ẋ · δ^{∂,1} H` and `ẋ₁ · δ^{∂,2} H`
vanish at `a` and `b`. -/
def HasZeroBoundaryExchangeAt {n : ℕ} (H : Jet2Space n → ℝ)
    (x : ℝ → ℝ → Fin n → ℝ) (t a b : ℝ) : Prop :=
  deriv (fun τ ↦ x τ a) t ⬝ᵥ boundaryOp1 H (x t) a = 0 ∧
  deriv (fun τ ↦ x τ b) t ⬝ᵥ boundaryOp1 H (x t) b = 0 ∧
  deriv (fun w ↦ deriv (fun τ ↦ x τ w) t) a ⬝ᵥ boundaryOp2 H (x t) a = 0 ∧
  deriv (fun w ↦ deriv (fun τ ↦ x τ w) t) b ⬝ᵥ boundaryOp2 H (x t) b = 0

@[simp] theorem hasZeroBoundaryExchangeAt_iff {n : ℕ} (H : Jet2Space n → ℝ)
    (x : ℝ → ℝ → Fin n → ℝ) (t a b : ℝ) :
    HasZeroBoundaryExchangeAt H x t a b ↔
      deriv (fun τ ↦ x τ a) t ⬝ᵥ boundaryOp1 H (x t) a = 0 ∧
      deriv (fun τ ↦ x τ b) t ⬝ᵥ boundaryOp1 H (x t) b = 0 ∧
      deriv (fun w ↦ deriv (fun τ ↦ x τ w) t) a ⬝ᵥ boundaryOp2 H (x t) a = 0 ∧
      deriv (fun w ↦ deriv (fun τ ↦ x τ w) t) b ⬝ᵥ boundaryOp2 H (x t) b = 0 := by rfl

/-- Zero boundary power exchange implies `boundaryPower H x t a b = 0`. -/
theorem boundaryPower_eq_zero_of_hasZeroBoundaryExchangeAt {n : ℕ} {H : Jet2Space n → ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {t a b : ℝ} (h : HasZeroBoundaryExchangeAt H x t a b) :
    boundaryPower H x t a b = 0 := by
  rcases (hasZeroBoundaryExchangeAt_iff H x t a b).mp h with ⟨h1a, h1b, h2a, h2b⟩
  rw [boundaryPower_def, h1a, h1b, h2a, h2b]
  ring

/-! ### 4. Continuity, integral factorization, power balance, and passivity -/

/-- Continuity of `variationalDeriv2 H q` on an open set `I_z` for `H ∈ C³` and `q ∈ C⁴`. -/
theorem continuousOn_variationalDeriv2 {n : ℕ} {H : Jet2Space n → ℝ} {q : ℝ → Fin n → ℝ}
    {I_z : Set ℝ} (hI_z : IsOpen I_z) (hH : ContDiff ℝ 3 H) (hq : ContDiffOn ℝ 4 q I_z) :
    ContinuousOn (fun z ↦ variationalDeriv2 H q z) I_z := by
  have hjet := contDiffOn_jet2Eval_of_isOpen hI_z hq (k := 2)
  refine continuousOn_pi.mpr fun α ↦ ?_
  have hp0 := ((contDiff_partialVal (k := 2) hH α).comp_contDiffOn hjet).continuousOn
  have hp1 := ((contDiff_partialDeriv1 (k := 2) hH α).comp_contDiffOn
    hjet).continuousOn_deriv_of_isOpen hI_z (by norm_num)
  have hp2_cd := (contDiff_partialDeriv2 (k := 2) hH α).comp_contDiffOn hjet
  have hp2 : ContinuousOn (iteratedDeriv 2 (fun z ↦ partialDeriv2 H α (jet2Eval q z))) I_z := by
    have heq : iteratedDeriv 2 (fun z ↦ partialDeriv2 H α (jet2Eval q z)) =
        deriv (deriv (fun z ↦ partialDeriv2 H α (jet2Eval q z))) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq]
    exact (hp2_cd.deriv_of_isOpen hI_z (m := 1) (by norm_num)).continuousOn_deriv_of_isOpen
      hI_z le_rfl
  rw [show (fun z ↦ variationalDeriv2 H q z α) = (fun z ↦ partialVal H α (jet2Eval q z)) -
      deriv (fun z ↦ partialDeriv1 H α (jet2Eval q z)) +
      iteratedDeriv 2 (fun z ↦ partialDeriv2 H α (jet2Eval q z)) from
    funext fun z ↦ variationalDeriv2_def H q z α]
  exact (hp0.sub hp1).add hp2

private lemma continuousOn_dotProduct {n : ℕ} {s : Set ℝ} {f g : ℝ → Fin n → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun z ↦ f z ⬝ᵥ g z) s := by
  refine continuousOn_finsetSum Finset.univ fun α _ ↦ ?_
  exact ((continuous_apply α).comp_continuousOn hf).mul
    ((continuous_apply α).comp_continuousOn hg)

private lemma continuousOn_mulVec {p q : ℕ} {s : Set ℝ}
    {A : ℝ → Matrix (Fin p) (Fin q) ℝ} {v : ℝ → Fin q → ℝ}
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun z ↦ A z *ᵥ v z) s := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  simp only [Matrix.mulVec_apply_eq_sum]
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  have hAi : ContinuousOn (fun z ↦ A z i) s := (continuous_apply i).comp_continuousOn hA
  have hAij : ContinuousOn (fun z ↦ A z i j) s := (continuous_apply j).comp_continuousOn hAi
  exact hAij.mul ((continuous_apply j).comp_continuousOn hv)

private lemma continuousOn_transpose_mulVec {p q : ℕ} {s : Set ℝ}
    {A : ℝ → Matrix (Fin p) (Fin q) ℝ} {v : ℝ → Fin p → ℝ}
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun z ↦ (A z)ᵀ *ᵥ v z) s :=
  continuousOn_mulVec
    (continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun i ↦
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hA)) hv

/-- Pull a constant (lumped) vector `u` out of an interval integral `∫ z in a..b, u ⬝ᵥ y z`. -/
theorem intervalIntegral_dotProduct_const_left {m : ℕ} (u : Fin m → ℝ)
    (y : ℝ → Fin m → ℝ) {a b : ℝ}
    (hy : ∀ ξ : Fin m, IntervalIntegrable (fun z ↦ y z ξ) volume a b) :
    (∫ z in a..b, u ⬝ᵥ y z) = u ⬝ᵥ (fun ξ ↦ ∫ z in a..b, y z ξ) := by
  have hint : ∀ ξ ∈ (Finset.univ : Finset (Fin m)),
      IntervalIntegrable (fun z ↦ u ξ * y z ξ) volume a b :=
    fun ξ _ ↦ (hy ξ).const_mul (u ξ)
  simp only [dotProduct]
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  exact intervalIntegral.integral_const_mul (u ξ) (fun z ↦ y z ξ)

/-- Vector-valued interval integral form of `intervalIntegral_dotProduct_const_left`. -/
theorem intervalIntegral_dotProduct_const_left_eq {m : ℕ} (u : Fin m → ℝ)
    (y : ℝ → Fin m → ℝ) {a b : ℝ} (hy : IntervalIntegrable y volume a b) :
    (∫ z in a..b, u ⬝ᵥ y z) = u ⬝ᵥ ∫ z in a..b, y z := by
  have hyc : ∀ ξ : Fin m, IntervalIntegrable (fun z ↦ y z ξ) volume a b := fun ξ ↦
    let L := ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) ξ
    ⟨L.integrable_comp hy.1, L.integrable_comp hy.2⟩
  rw [intervalIntegral_dotProduct_const_left u y hyc]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  congr 1
  exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ)
    ξ).intervalIntegral_comp_comm hy

/-- Exact power-balance relation (Eq. (3)) for a 1D port-Hamiltonian PDE trajectory with
spatially varying input `u(t, z)`. -/
theorem hasDerivAt_hamiltonianFunctional_ph_spatial {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → ℝ → Fin m → ℝ}
    {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hJ : IsSkewSymmOp J) (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t)
    (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (htraj : IsPdePhTrajectorySpatialOn J R G H x u I_t I_z)
    (hIntR : IntervalIntegrable
      (fun z ↦ variationalDeriv2 H (x t₀) z ⬝ᵥ
        R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) volume a b)
    (hIntU : IntervalIntegrable (fun z ↦ u t₀ z ⬝ᵥ pdePhOutput G H (x t₀) z) volume a b) :
    HasDerivAt (fun t ↦ hamiltonianFunctional H (x t) a b)
      (-(∫ z in a..b, variationalDeriv2 H (x t₀) z ⬝ᵥ
          R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) +
        (∫ z in a..b, u t₀ z ⬝ᵥ pdePhOutput G H (x t₀) z) +
        boundaryPower H x t₀ a b) t₀ := by
  have hd := hasDerivAt_hamiltonianFunctional hI_t hI_z ht₀ hab hIcc hH hx
  refine hd.congr_deriv ?_
  have hcongr : (∫ z in a..b, deriv (fun τ ↦ x τ z) t₀ ⬝ᵥ variationalDeriv2 H (x t₀) z) =
      ∫ z in a..b, (-(variationalDeriv2 H (x t₀) z ⬝ᵥ
          R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) +
        u t₀ z ⬝ᵥ pdePhOutput G H (x t₀) z) := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    have hz_I : z ∈ I_z := hIcc (by rwa [uIcc_of_le hab] at hz)
    rw [htraj.deriv_eq ht₀ hz_I, pdePhRhs_dot_variationalDeriv2 hJ]
  have hIntR_neg : IntervalIntegrable
      (fun z ↦ -(variationalDeriv2 H (x t₀) z ⬝ᵥ
        R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z)) volume a b := hIntR.neg
  rw [boundaryPower_def, hcongr, intervalIntegral.integral_add hIntR_neg hIntU,
    intervalIntegral.integral_neg]

private lemma continuousOn_variationalDeriv2_uIcc {n : ℕ} {H : Jet2Space n → ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z)
    (hH : ContDiff ℝ 3 H) (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z)) :
    ContinuousOn (fun z ↦ variationalDeriv2 H (x t₀) z) (uIcc a b) := by
  have hx_t0 : ContDiffOn ℝ 4 (x t₀) I_z :=
    hx.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz ↦ ⟨ht₀, hz⟩
  rw [uIcc_of_le hab]
  exact (continuousOn_variationalDeriv2 hI_z hH hx_t0).mono hIcc

private lemma intervalIntegrable_diss_of_continuousOn {n : ℕ}
    {R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {H : Jet2Space n → ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z)
    (hH : ContDiff ℝ 3 H) (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hR_cont : ContinuousOn (fun z ↦ R (jet4Eval (x t₀) z)) (Icc a b)) :
    IntervalIntegrable
      (fun z ↦ variationalDeriv2 H (x t₀) z ⬝ᵥ
        R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) volume a b := by
  have hvd := continuousOn_variationalDeriv2_uIcc hI_z ht₀ hab hIcc hH hx
  rw [← uIcc_of_le hab] at hR_cont
  exact (continuousOn_dotProduct hvd (continuousOn_mulVec hR_cont hvd)).intervalIntegrable

private lemma intervalIntegrable_output_of_continuousOn {m n : ℕ}
    {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ} {H : Jet2Space n → ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z)
    (hH : ContDiff ℝ 3 H) (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hG_cont : ContinuousOn (fun z ↦ G (jet4Eval (x t₀) z)) (Icc a b)) :
    ContinuousOn (fun z ↦ pdePhOutput G H (x t₀) z) (uIcc a b) := by
  have hvd := continuousOn_variationalDeriv2_uIcc hI_z ht₀ hab hIcc hH hx
  rw [← uIcc_of_le hab] at hG_cont
  simpa only [pdePhOutput_def] using continuousOn_transpose_mulVec hG_cont hvd

/-- Continuity-based corollary of `hasDerivAt_hamiltonianFunctional_ph_spatial` (Eq. (3)). -/
theorem hasDerivAt_hamiltonianFunctional_ph_spatial_of_continuousOn {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → ℝ → Fin m → ℝ}
    {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hJ : IsSkewSymmOp J) (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t)
    (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (htraj : IsPdePhTrajectorySpatialOn J R G H x u I_t I_z)
    (hR_cont : ContinuousOn (fun z ↦ R (jet4Eval (x t₀) z)) (Icc a b))
    (hG_cont : ContinuousOn (fun z ↦ G (jet4Eval (x t₀) z)) (Icc a b))
    (hu_cont : ContinuousOn (u t₀) (Icc a b)) :
    HasDerivAt (fun t ↦ hamiltonianFunctional H (x t) a b)
      (-(∫ z in a..b, variationalDeriv2 H (x t₀) z ⬝ᵥ
          R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) +
        (∫ z in a..b, u t₀ z ⬝ᵥ pdePhOutput G H (x t₀) z) +
        boundaryPower H x t₀ a b) t₀ := by
  have hR_int := intervalIntegrable_diss_of_continuousOn hI_z ht₀ hab hIcc hH hx hR_cont
  have hy_cont := intervalIntegrable_output_of_continuousOn hI_z ht₀ hab hIcc hH hx hG_cont
  rw [← uIcc_of_le hab] at hu_cont
  exact hasDerivAt_hamiltonianFunctional_ph_spatial hJ hI_t hI_z ht₀ hab hIcc hH hx htraj
    hR_int (continuousOn_dotProduct hu_cont hy_cont).intervalIntegrable

/-- Local power-balance relation with zero boundary power exchange and unfactored supply
(Eq. (6), spatial form). -/
theorem hasDerivAt_hamiltonianFunctional_ph_integral {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hJ : IsSkewSymmOp J) (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t)
    (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (htraj : IsPdePhTrajectoryOn J R G H x u I_t I_z) (hb : boundaryPower H x t₀ a b = 0)
    (hIntR : IntervalIntegrable
      (fun z ↦ variationalDeriv2 H (x t₀) z ⬝ᵥ
        R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) volume a b)
    (hIntU : IntervalIntegrable (fun z ↦ u t₀ ⬝ᵥ pdePhOutput G H (x t₀) z) volume a b) :
    HasDerivAt (fun t ↦ hamiltonianFunctional H (x t) a b)
      (-(∫ z in a..b, variationalDeriv2 H (x t₀) z ⬝ᵥ
          R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) +
        (∫ z in a..b, u t₀ ⬝ᵥ pdePhOutput G H (x t₀) z)) t₀ := by
  have hd := hasDerivAt_hamiltonianFunctional_ph_spatial hJ hI_t hI_z ht₀ hab hIcc hH hx
    htraj.spatial hIntR hIntU
  simpa only [hb, add_zero] using hd

/-- Exact power-balance relation (Eq. (6)) for a 1D port-Hamiltonian PDE with lumped input `u(t)`
and zero boundary power exchange, factoring `u(t₀)` out of the collocated output integral. -/
theorem hasDerivAt_hamiltonianFunctional_ph {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hJ : IsSkewSymmOp J) (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t)
    (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (htraj : IsPdePhTrajectoryOn J R G H x u I_t I_z) (hb : boundaryPower H x t₀ a b = 0)
    (hIntR : IntervalIntegrable
      (fun z ↦ variationalDeriv2 H (x t₀) z ⬝ᵥ
        R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) volume a b)
    (hIntY : ∀ ξ : Fin m, IntervalIntegrable (fun z ↦ pdePhOutput G H (x t₀) z ξ) volume a b) :
    HasDerivAt (fun t ↦ hamiltonianFunctional H (x t) a b)
      (-(∫ z in a..b, variationalDeriv2 H (x t₀) z ⬝ᵥ
          R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) +
        u t₀ ⬝ᵥ (fun ξ ↦ ∫ z in a..b, pdePhOutput G H (x t₀) z ξ)) t₀ := by
  have hIntU : IntervalIntegrable (fun z ↦ u t₀ ⬝ᵥ pdePhOutput G H (x t₀) z) volume a b := by
    have heq : (fun z ↦ u t₀ ⬝ᵥ pdePhOutput G H (x t₀) z) =
        ∑ ξ : Fin m, fun z ↦ u t₀ ξ * pdePhOutput G H (x t₀) z ξ := by ext z; simp [dotProduct]
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ fun ξ _ ↦ (hIntY ξ).const_mul (u t₀ ξ)
  have hd := hasDerivAt_hamiltonianFunctional_ph_integral hJ hI_t hI_z ht₀ hab hIcc hH hx htraj
    hb hIntR hIntU
  rwa [intervalIntegral_dotProduct_const_left (u t₀) (pdePhOutput G H (x t₀)) hIntY] at hd

/-- Continuity-based corollary of `hasDerivAt_hamiltonianFunctional_ph` under
`HasZeroBoundaryExchangeAt`. -/
theorem hasDerivAt_hamiltonianFunctional_ph_of_continuousOn {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hJ : IsSkewSymmOp J) (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t)
    (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (htraj : IsPdePhTrajectoryOn J R G H x u I_t I_z)
    (hb : HasZeroBoundaryExchangeAt H x t₀ a b)
    (hR_cont : ContinuousOn (fun z ↦ R (jet4Eval (x t₀) z)) (Icc a b))
    (hG_cont : ContinuousOn (fun z ↦ G (jet4Eval (x t₀) z)) (Icc a b)) :
    HasDerivAt (fun t ↦ hamiltonianFunctional H (x t) a b)
      (-(∫ z in a..b, variationalDeriv2 H (x t₀) z ⬝ᵥ
          R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) +
        u t₀ ⬝ᵥ (fun ξ ↦ ∫ z in a..b, pdePhOutput G H (x t₀) z ξ)) t₀ := by
  have hR_int := intervalIntegrable_diss_of_continuousOn hI_z ht₀ hab hIcc hH hx hR_cont
  have hy_cont := intervalIntegrable_output_of_continuousOn hI_z ht₀ hab hIcc hH hx hG_cont
  have hY_int : ∀ ξ : Fin m,
      IntervalIntegrable (fun z ↦ pdePhOutput G H (x t₀) z ξ) volume a b := fun ξ ↦
    ((continuous_apply ξ).comp_continuousOn hy_cont).intervalIntegrable
  exact hasDerivAt_hamiltonianFunctional_ph hJ hI_t hI_z ht₀ hab hIcc hH hx htraj
    (boundaryPower_eq_zero_of_hasZeroBoundaryExchangeAt hb) hR_int hY_int

/-- Spatial passivity bound: for `IsPosSemidefOp R` and zero boundary power exchange,
`d/dt H ≤ ∫ z in a..b, u(t₀, z) ⬝ᵥ y(t₀, z)`. -/
theorem deriv_hamiltonianFunctional_ph_spatial_le_supply {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → ℝ → Fin m → ℝ}
    {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hJ : IsSkewSymmOp J) (hR : IsPosSemidefOp R) (hI_t : IsOpen I_t) (hI_z : IsOpen I_z)
    (ht₀ : t₀ ∈ I_t) (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (htraj : IsPdePhTrajectorySpatialOn J R G H x u I_t I_z) (hb : boundaryPower H x t₀ a b = 0)
    (hIntR : IntervalIntegrable
      (fun z ↦ variationalDeriv2 H (x t₀) z ⬝ᵥ
        R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) volume a b)
    (hIntU : IntervalIntegrable (fun z ↦ u t₀ z ⬝ᵥ pdePhOutput G H (x t₀) z) volume a b) :
    deriv (fun t ↦ hamiltonianFunctional H (x t) a b) t₀ ≤
      ∫ z in a..b, u t₀ z ⬝ᵥ pdePhOutput G H (x t₀) z := by
  have hd := hasDerivAt_hamiltonianFunctional_ph_spatial hJ hI_t hI_z ht₀ hab hIcc hH hx htraj
    hIntR hIntU
  have hnonneg : 0 ≤ ∫ z in a..b, variationalDeriv2 H (x t₀) z ⬝ᵥ
      R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z :=
    intervalIntegral.integral_nonneg hab fun z _ ↦ posSemidefOp_dotProduct_mulVec_nonneg hR _ _
  rw [hd.deriv, hb, add_zero]
  linarith

/-- Passivity bound: for `IsPosSemidefOp R` and zero boundary power exchange, the time derivative
of the Hamiltonian functional is bounded above by the supplied port power `u t₀ ⬝ᵥ ∫ y`. -/
theorem deriv_hamiltonianFunctional_ph_le_supply {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hJ : IsSkewSymmOp J) (hR : IsPosSemidefOp R) (hI_t : IsOpen I_t) (hI_z : IsOpen I_z)
    (ht₀ : t₀ ∈ I_t) (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (htraj : IsPdePhTrajectoryOn J R G H x u I_t I_z) (hb : boundaryPower H x t₀ a b = 0)
    (hIntR : IntervalIntegrable
      (fun z ↦ variationalDeriv2 H (x t₀) z ⬝ᵥ
        R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) volume a b)
    (hIntY : ∀ ξ : Fin m, IntervalIntegrable (fun z ↦ pdePhOutput G H (x t₀) z ξ) volume a b) :
    deriv (fun t ↦ hamiltonianFunctional H (x t) a b) t₀ ≤
      u t₀ ⬝ᵥ (fun ξ ↦ ∫ z in a..b, pdePhOutput G H (x t₀) z ξ) := by
  have hd := hasDerivAt_hamiltonianFunctional_ph hJ hI_t hI_z ht₀ hab hIcc hH hx htraj hb hIntR
    hIntY
  have hnonneg : 0 ≤ ∫ z in a..b, variationalDeriv2 H (x t₀) z ⬝ᵥ
      R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z :=
    intervalIntegral.integral_nonneg hab fun z _ ↦ posSemidefOp_dotProduct_mulVec_nonneg hR _ _
  rw [hd.deriv]
  linarith

/-- Energy dissipation for zero input: when `u t₀ = 0`, `IsPosSemidefOp R`, and boundary power
exchange vanishes, `d/dt H ≤ 0`. -/
theorem deriv_hamiltonianFunctional_ph_le_zero {m n : ℕ}
    {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ} {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
    {H : Jet2Space n → ℝ} {x : ℝ → ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hJ : IsSkewSymmOp J) (hR : IsPosSemidefOp R) (hI_t : IsOpen I_t) (hI_z : IsOpen I_z)
    (ht₀ : t₀ ∈ I_t) (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (htraj : IsPdePhTrajectoryOn J R G H x u I_t I_z)
    (hb : boundaryPower H x t₀ a b = 0) (hu : u t₀ = 0)
    (hIntR : IntervalIntegrable
      (fun z ↦ variationalDeriv2 H (x t₀) z ⬝ᵥ
        R (jet4Eval (x t₀) z) *ᵥ variationalDeriv2 H (x t₀) z) volume a b) :
    deriv (fun t ↦ hamiltonianFunctional H (x t) a b) t₀ ≤ 0 := by
  have hIntU : IntervalIntegrable (fun z ↦ u t₀ ⬝ᵥ pdePhOutput G H (x t₀) z) volume a b := by
    simp [hu]
  have hs := deriv_hamiltonianFunctional_ph_spatial_le_supply hJ hR hI_t hI_z ht₀ hab hIcc hH hx
    htraj.spatial hb hIntR hIntU
  simpa [hu] using hs

/-! ### 5. Non-vacuity witnesses on a second-order 1D pH system -/

/-- Witness Hamiltonian density `H = ½ p² + ½ w₁₁²` on `Jet2Space 2`. -/
noncomputable def beamSineHamiltonian (p : Jet2Space 2) : ℝ :=
  (1 / 2 : ℝ) * (p.2.1 1) ^ 2 + (1 / 2 : ℝ) * (p.2.2.2 0) ^ 2

theorem beamSineHamiltonian_def (p : Jet2Space 2) :
    beamSineHamiltonian p = (1 / 2 : ℝ) * (p.2.1 1) ^ 2 + (1 / 2 : ℝ) * (p.2.2.2 0) ^ 2 := by
  rfl

/-- Witness skew-symmetric interconnection matrix `J = [[0, 1], [-1, 0]]`. -/
def beamSineJ (_ : Jet4Space 2) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

theorem beamSineJ_def (p : Jet4Space 2) : beamSineJ p = !![0, 1; -1, 0] := by rfl

/-- Witness zero dissipation operator `R = 0`. -/
def beamSineR (_ : Jet4Space 2) : Matrix (Fin 2) (Fin 2) ℝ := 0

theorem beamSineR_def (p : Jet4Space 2) : beamSineR p = 0 := by rfl

/-- Witness spatial input matrix `G(z) = [0, sin(π z)]ᵀ`. -/
noncomputable def beamSineG (p : Jet4Space 2) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![0; Real.sin (Real.pi * p.1)]

theorem beamSineG_def (p : Jet4Space 2) :
    beamSineG p = !![0; Real.sin (Real.pi * p.1)] := by rfl

/-- Witness state `x(t, z) = (e^{-t} sin(π z), -e^{-t} sin(π z))`. -/
noncomputable def beamSineState (t z : ℝ) : Fin 2 → ℝ :=
  (Real.exp (-t) * Real.sin (Real.pi * z)) • ![(1 : ℝ), -1]

theorem beamSineState_def (t z : ℝ) :
    beamSineState t z = (Real.exp (-t) * Real.sin (Real.pi * z)) • ![(1 : ℝ), -1] := by rfl

@[simp] theorem beamSineState_apply_zero (t z : ℝ) :
    beamSineState t z 0 = Real.exp (-t) * Real.sin (Real.pi * z) := by simp [beamSineState_def]

@[simp] theorem beamSineState_apply_one (t z : ℝ) :
    beamSineState t z 1 = -(Real.exp (-t) * Real.sin (Real.pi * z)) := by simp [beamSineState_def]

/-- Witness lumped input `u(t) = (1 + π⁴) e^{-t}`. -/
noncomputable def beamSineInput (t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (1 + Real.pi ^ 4) * Real.exp (-t)

theorem beamSineInput_def (t : ℝ) :
    beamSineInput t = fun _ ↦ (1 + Real.pi ^ 4) * Real.exp (-t) := by rfl

private lemma beamSineHamiltonian_partialVal (α : Fin 2) (p : Jet2Space 2) :
    partialVal beamSineHamiltonian α p = if α = 1 then p.2.1 1 else 0 := by
  rw [partialVal_def]
  have hp := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ)
    1).hasFDerivAt (x := p.2.1)
  have hf := ((hp.pow 2).const_mul (1 / 2 : ℝ)).add_const ((1 / 2 : ℝ) * (p.2.2.2 0) ^ 2)
  have hf' : HasFDerivAt (fun v : Fin 2 → ℝ ↦ beamSineHamiltonian (p.1, v, p.2.2.1, p.2.2.2))
      ((p.2.1 1) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) p.2.1 :=
    hf.congr_fderiv (by ext v; simp [smul_smul])
  rw [hf'.fderiv]
  fin_cases α <;> simp

private lemma beamSineHamiltonian_partialDeriv1 (α : Fin 2) (p : Jet2Space 2) :
    partialDeriv1 beamSineHamiltonian α p = 0 := by
  rw [partialDeriv1_def, show (fun v ↦ beamSineHamiltonian (p.1, p.2.1, v, p.2.2.2)) =
    fun _ ↦ beamSineHamiltonian p from rfl]; simp

private lemma beamSineHamiltonian_partialDeriv2 (α : Fin 2) (p : Jet2Space 2) :
    partialDeriv2 beamSineHamiltonian α p = if α = 0 then p.2.2.2 0 else 0 := by
  rw [partialDeriv2_def]
  have hp := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ)
    0).hasFDerivAt (x := p.2.2.2)
  have hf := ((hp.pow 2).const_mul (1 / 2 : ℝ)).const_add ((1 / 2 : ℝ) * (p.2.1 1) ^ 2)
  have hf' : HasFDerivAt (fun v : Fin 2 → ℝ ↦ beamSineHamiltonian (p.1, p.2.1, p.2.2.1, v))
      ((p.2.2.2 0) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) p.2.2.2 :=
    hf.congr_fderiv (by ext v; simp [smul_smul])
  rw [hf'.fderiv]
  fin_cases α <;> simp

private lemma iteratedDeriv2_sin_pi_mul :
    iteratedDeriv 2 (fun z ↦ Real.sin (Real.pi * z)) =
      fun z ↦ -(Real.pi ^ 2) * Real.sin (Real.pi * z) := by
  have h1 : deriv (fun z ↦ Real.sin (Real.pi * z)) =
      fun z ↦ Real.pi * Real.cos (Real.pi * z) := funext fun z ↦
    ((Real.hasDerivAt_sin (Real.pi * z)).comp z
      ((hasDerivAt_id z).const_mul Real.pi)).deriv.trans (by ring)
  have h2 : deriv (fun z ↦ Real.cos (Real.pi * z)) =
      fun z ↦ -(Real.pi * Real.sin (Real.pi * z)) := funext fun z ↦
    ((Real.hasDerivAt_cos (Real.pi * z)).comp z
      ((hasDerivAt_id z).const_mul Real.pi)).deriv.trans (by ring)
  ext z; rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const_mul_field, h2]; ring

private lemma iteratedDeriv2_beamSineState (t z : ℝ) :
    iteratedDeriv 2 (beamSineState t) z =
      (-(Real.pi ^ 2) * Real.exp (-t) * Real.sin (Real.pi * z)) • ![(1 : ℝ), -1] := by
  have hs : ContDiffAt ℝ 2 (fun w ↦ Real.exp (-t) * Real.sin (Real.pi * w)) z :=
    contDiffAt_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt
  change iteratedDeriv 2
      (fun w ↦ (Real.exp (-t) * Real.sin (Real.pi * w)) • ![(1 : ℝ), -1]) z = _
  rw [iteratedDeriv_smul_const hs, iteratedDeriv_const_mul_field, iteratedDeriv2_sin_pi_mul]
  ring_nf

private lemma beamSine_variationalDeriv2 (t z : ℝ) :
    variationalDeriv2 beamSineHamiltonian (beamSineState t) z =
      ![Real.pi ^ 4 * (Real.exp (-t) * Real.sin (Real.pi * z)),
        -(Real.exp (-t) * Real.sin (Real.pi * z))] := by
  ext α
  have hp1 : (fun w ↦ partialDeriv1 beamSineHamiltonian α (jet2Eval (beamSineState t) w)) =
      fun _ ↦ 0 := funext fun _ ↦ beamSineHamiltonian_partialDeriv1 α _
  rw [variationalDeriv2_def, hp1, deriv_const, sub_zero, beamSineHamiltonian_partialVal]
  fin_cases α
  · have hp2 : (fun w ↦ partialDeriv2 beamSineHamiltonian 0 (jet2Eval (beamSineState t) w)) =
        fun w ↦ -(Real.pi ^ 2) * (Real.exp (-t) * Real.sin (Real.pi * w)) := funext fun w ↦ by
      rw [beamSineHamiltonian_partialDeriv2]
      simp [jet2Eval_snd_snd_snd, iteratedDeriv2_beamSineState, mul_assoc]
    change 0 + iteratedDeriv 2
        (fun w ↦ partialDeriv2 beamSineHamiltonian 0 (jet2Eval (beamSineState t) w)) z = _
    rw [hp2, zero_add, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv2_sin_pi_mul]
    simp; ring
  · have hp2 : (fun w ↦ partialDeriv2 beamSineHamiltonian 1 (jet2Eval (beamSineState t) w)) =
        fun _ ↦ 0 := funext fun _ ↦ by rw [beamSineHamiltonian_partialDeriv2]; simp
    change (if (1 : Fin 2) = 1 then (jet2Eval (beamSineState t) z).2.1 1 else 0) +
        iteratedDeriv 2
          (fun w ↦ partialDeriv2 beamSineHamiltonian 1 (jet2Eval (beamSineState t) w)) z = _
    rw [hp2, iteratedDeriv_const]; simp

private lemma beamSine_integral_sin_sq :
    (∫ z in (0 : ℝ)..1, Real.sin (Real.pi * z) ^ 2) = 1 / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x ^ 2) Real.pi_ne_zero,
    mul_zero, mul_one, integral_sin_sq]
  simp only [Real.sin_zero, Real.cos_zero, mul_one, Real.sin_pi, zero_mul, sub_self, zero_add,
    sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private lemma exp_neg_mul_exp_neg (t : ℝ) :
    Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by rw [← Real.exp_add]; ring_nf

private lemma beamSine_isSkewSymmOp : IsSkewSymmOp beamSineJ :=
  (isSkewSymmOp_iff _).mpr fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [beamSineJ_def]

private lemma beamSine_contDiff_H : ContDiff ℝ 3 beamSineHamiltonian := by
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).contDiff.comp
    (contDiff_fst.comp contDiff_snd) : ContDiff ℝ 3 (fun p : Jet2Space 2 ↦ p.2.1 1))
  have h2 := ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff.comp
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)) :
      ContDiff ℝ 3 (fun p : Jet2Space 2 ↦ p.2.2.2 0))
  exact (contDiff_const.mul (h1.pow 2)).add (contDiff_const.mul (h2.pow 2))

private lemma beamSine_contDiff_state : ContDiff ℝ 4 (Function.uncurry beamSineState) :=
  ((Real.contDiff_exp.comp contDiff_fst.neg).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))).smul contDiff_const

private lemma beamSine_hasZeroBoundaryExchangeAt (t₀ : ℝ) :
    HasZeroBoundaryExchangeAt beamSineHamiltonian beamSineState t₀ 0 1 := by
  have hxz : ∀ z ∈ ({0, 1} : Set ℝ), (fun τ ↦ beamSineState τ z) = 0 := fun _ hz ↦ by
    rcases hz with rfl | rfl <;> ext _ α <;> fin_cases α <;> simp
  have hb2 : ∀ z ∈ ({0, 1} : Set ℝ), boundaryOp2 beamSineHamiltonian (beamSineState t₀) z = 0 :=
    fun _ hz ↦ by
      rcases hz with rfl | rfl <;> ext α <;> fin_cases α <;>
        simp [boundaryOp2_def, beamSineHamiltonian_partialDeriv2, iteratedDeriv2_beamSineState]
  simp [hasZeroBoundaryExchangeAt_iff, hxz 0 (by simp), hxz 1 (by simp),
    hb2 0 (by simp), hb2 1 (by simp)]

private lemma beamSine_hamiltonianFunctional_eq (t : ℝ) :
    hamiltonianFunctional beamSineHamiltonian (beamSineState t) 0 1 =
      (1 / 4 : ℝ) * (1 + Real.pi ^ 4) * Real.exp (-2 * t) := by
  rw [hamiltonianFunctional_def]
  have hfun : (fun z ↦ beamSineHamiltonian (jet2Eval (beamSineState t) z)) =
      fun z ↦ ((1 / 2 : ℝ) * (1 + Real.pi ^ 4) * Real.exp (-2 * t)) *
        Real.sin (Real.pi * z) ^ 2 := funext fun z ↦ by
    rw [beamSineHamiltonian_def, jet2Eval_snd_fst, jet2Eval_snd_snd_snd, beamSineState_apply_one,
      show iteratedDeriv 2 (beamSineState t) z 0 =
        -(Real.pi ^ 2) * Real.exp (-t) * Real.sin (Real.pi * z) by
        simp [iteratedDeriv2_beamSineState],
      ← exp_neg_mul_exp_neg t]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, beamSine_integral_sin_sq]; ring

private lemma beamSine_hasDerivAt_hamiltonianFunctional (t₀ : ℝ) :
    HasDerivAt (fun t ↦ hamiltonianFunctional beamSineHamiltonian (beamSineState t) 0 1)
      (-(1 / 2 : ℝ) * (1 + Real.pi ^ 4) * Real.exp (-2 * t₀)) t₀ := by
  rw [funext beamSine_hamiltonianFunctional_eq]
  have h := (Real.hasDerivAt_exp (-2 * t₀)).comp t₀ ((hasDerivAt_id t₀).const_mul (-2 : ℝ))
  exact (h.const_mul ((1 / 4 : ℝ) * (1 + Real.pi ^ 4))).congr_deriv (by ring)

private lemma beamSine_integral_output_eq (t₀ : ℝ) :
    (∫ z in (0 : ℝ)..1, pdePhOutput beamSineG beamSineHamiltonian (beamSineState t₀) z 0) =
      -(1 / 2 : ℝ) * Real.exp (-t₀) := by
  have hfun : (fun z ↦ pdePhOutput beamSineG beamSineHamiltonian (beamSineState t₀) z 0) =
      fun z ↦ (-Real.exp (-t₀)) * Real.sin (Real.pi * z) ^ 2 := funext fun z ↦ by
    simp only [pdePhOutput_apply, beamSineG_def, jet4Eval_fst, beamSine_variationalDeriv2,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, zero_add]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, beamSine_integral_sin_sq]; ring

private lemma beamSine_state_hasDerivAt (t z : ℝ) :
    HasDerivAt (fun τ ↦ beamSineState τ z)
      ((-(Real.exp (-t) * Real.sin (Real.pi * z))) • ![(1 : ℝ), -1]) t := by
  have h1 := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).mul_const
    (Real.sin (Real.pi * z))
  exact (h1.congr_deriv (by ring)).smul_const ![(1 : ℝ), -1]

/-- Non-vacuity witness on a genuine non-zero 1D second-order port-Hamiltonian system on `[0, 1]`
with `n = 2`, `m = 1`, `H = ½ p² + ½ w₁₁²`, `x(t, z) = (e^{-t} sin(π z), -e^{-t} sin(π z))`,
and `u(t) = (1 + π⁴) e^{-t}`. -/
theorem nonvacuity_pdePhSystem_witness (t₀ : ℝ) :
    IsSkewSymmOp beamSineJ ∧
    IsPosSemidefOp beamSineR ∧
    ContDiff ℝ 3 beamSineHamiltonian ∧
    ContDiff ℝ 4 (Function.uncurry beamSineState) ∧
    IsPdePhTrajectoryOn beamSineJ beamSineR beamSineG beamSineHamiltonian
      beamSineState beamSineInput univ univ ∧
    HasZeroBoundaryExchangeAt beamSineHamiltonian beamSineState t₀ 0 1 ∧
    hamiltonianFunctional beamSineHamiltonian (beamSineState t₀) 0 1 =
      (1 / 4 : ℝ) * (1 + Real.pi ^ 4) * Real.exp (-2 * t₀) ∧
    HasDerivAt (fun t ↦ hamiltonianFunctional beamSineHamiltonian (beamSineState t) 0 1)
      (-(1 / 2 : ℝ) * (1 + Real.pi ^ 4) * Real.exp (-2 * t₀)) t₀ ∧
    (-(∫ z in (0 : ℝ)..1,
        variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z ⬝ᵥ
          beamSineR (jet4Eval (beamSineState t₀) z) *ᵥ
            variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z) +
      beamSineInput t₀ ⬝ᵥ
        (fun ξ ↦ ∫ z in (0 : ℝ)..1,
          pdePhOutput beamSineG beamSineHamiltonian (beamSineState t₀) z ξ)) =
      -(1 / 2 : ℝ) * (1 + Real.pi ^ 4) * Real.exp (-2 * t₀) := by
  have hR : IsPosSemidefOp beamSineR :=
    (isPosSemidefOp_iff _).mpr fun _ ↦ by rw [beamSineR_def]; exact Matrix.PosSemidef.zero
  have htraj : IsPdePhTrajectoryOn beamSineJ beamSineR beamSineG beamSineHamiltonian
      beamSineState beamSineInput univ univ :=
    (isPdePhTrajectoryOn_iff ..).mpr fun t _ z _ ↦ (beamSine_state_hasDerivAt t z).congr_deriv
      (by
        ext α; rw [pdePhRhs_apply]; fin_cases α
        · simp [beamSineJ_def, beamSineR_def, beamSineG_def, beamSine_variationalDeriv2,
            Fin.sum_univ_two]
        · simp [beamSineJ_def, beamSineR_def, beamSineG_def, beamSineInput_def,
            beamSine_variationalDeriv2, Fin.sum_univ_two]; ring)
  have hrhs_val :
      (-(∫ z in (0 : ℝ)..1,
          variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z ⬝ᵥ
            beamSineR (jet4Eval (beamSineState t₀) z) *ᵥ
              variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z) +
        beamSineInput t₀ ⬝ᵥ
          (fun ξ ↦ ∫ z in (0 : ℝ)..1,
            pdePhOutput beamSineG beamSineHamiltonian (beamSineState t₀) z ξ)) =
        -(1 / 2 : ℝ) * (1 + Real.pi ^ 4) * Real.exp (-2 * t₀) := by
    have hR0 : (∫ z in (0 : ℝ)..1, variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z ⬝ᵥ
        beamSineR (jet4Eval (beamSineState t₀) z) *ᵥ
          variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z) = 0 := by
      simp [beamSineR_def]
    rw [hR0, neg_zero, zero_add, dotProduct, Fin.sum_univ_one, beamSineInput_def,
      beamSine_integral_output_eq, ← exp_neg_mul_exp_neg t₀]; ring
  exact ⟨beamSine_isSkewSymmOp, hR, beamSine_contDiff_H, beamSine_contDiff_state, htraj,
    beamSine_hasZeroBoundaryExchangeAt t₀, beamSine_hamiltonianFunctional_eq t₀,
    beamSine_hasDerivAt_hamiltonianFunctional t₀, hrhs_val⟩

/-- Non-vacuity witness with strictly non-zero dissipation `R = diag(0, 1)` and
`u(t) = π⁴ e^{-t}` satisfying `IsPosSemidefOp`, `IsPdePhTrajectoryOn`, and exact power balance. -/
theorem nonvacuity_nonzero_dissipation_witness (t₀ : ℝ) :
    let R : Jet4Space 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 0; 0, 1]
    let u : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.pi ^ 4 * Real.exp (-t)
    IsPosSemidefOp R ∧
    IsPdePhTrajectoryOn beamSineJ R beamSineG beamSineHamiltonian beamSineState u univ univ ∧
    (-(∫ z in (0 : ℝ)..1,
        variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z ⬝ᵥ
          R (jet4Eval (beamSineState t₀) z) *ᵥ
            variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z) +
      u t₀ ⬝ᵥ
        (fun ξ ↦ ∫ z in (0 : ℝ)..1,
          pdePhOutput beamSineG beamSineHamiltonian (beamSineState t₀) z ξ)) =
      -(1 / 2 : ℝ) * (1 + Real.pi ^ 4) * Real.exp (-2 * t₀) := by
  intro R u
  have hR : IsPosSemidefOp R := (isPosSemidefOp_iff _).mpr fun _ ↦
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [R])
      fun v ↦ by
        simp only [star_trivial, dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, R,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, one_mul,
          mul_zero, zero_add]
        exact mul_self_nonneg (v 1)
  have htraj : IsPdePhTrajectoryOn beamSineJ R beamSineG beamSineHamiltonian
      beamSineState u univ univ :=
    (isPdePhTrajectoryOn_iff ..).mpr fun t _ z _ ↦ (beamSine_state_hasDerivAt t z).congr_deriv
      (by
        ext α; rw [pdePhRhs_apply]; fin_cases α
        · simp [beamSineJ_def, beamSineG_def, beamSine_variationalDeriv2, Fin.sum_univ_two, R]
        · simp [beamSineJ_def, beamSineG_def, beamSine_variationalDeriv2, Fin.sum_univ_two, R, u]
          ring)
  have hrhs :
      (-(∫ z in (0 : ℝ)..1,
          variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z ⬝ᵥ
            R (jet4Eval (beamSineState t₀) z) *ᵥ
              variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z) +
        u t₀ ⬝ᵥ
          (fun ξ ↦ ∫ z in (0 : ℝ)..1,
            pdePhOutput beamSineG beamSineHamiltonian (beamSineState t₀) z ξ)) =
        -(1 / 2 : ℝ) * (1 + Real.pi ^ 4) * Real.exp (-2 * t₀) := by
    have hfun : (fun z ↦ variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z ⬝ᵥ
          R (jet4Eval (beamSineState t₀) z) *ᵥ
            variationalDeriv2 beamSineHamiltonian (beamSineState t₀) z) =
        fun z ↦ Real.exp (-2 * t₀) * Real.sin (Real.pi * z) ^ 2 := funext fun z ↦ by
      simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
        beamSine_variationalDeriv2, R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero, one_mul, mul_zero, zero_add]
      rw [← exp_neg_mul_exp_neg t₀]; ring
    rw [hfun, intervalIntegral.integral_const_mul, beamSine_integral_sin_sq, dotProduct,
      Fin.sum_univ_one, beamSine_integral_output_eq]
    dsimp [u]; rw [← exp_neg_mul_exp_neg t₀]; ring
  exact ⟨hR, htraj, hrhs⟩

end Papers.arxiv_1811_09672
