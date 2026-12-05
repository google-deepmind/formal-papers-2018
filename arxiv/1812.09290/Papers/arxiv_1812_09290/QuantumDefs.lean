module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Harry Buhrman, Debbie Leung,
   Teresa Piovesan, Florian Speelman, "Round elimination in exact communication complexity",
   arXiv:1812.09290, https://arxiv.org/abs/1812.09290, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2015.206. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Interactive Quantum Communication Protocols for `arXiv:1812.09290`

Defines the interactive two-party exact quantum communication protocol model (`QuantumProtocol`,
`QuantumProtocol.Scheme`), communication steps (`aliceStep`, `bobStep`), round-bounded and
unrestricted exact quantum communication complexity (`oneRoundQuantumCC`, `rRoundQuantumCC`,
`quantumCC`), and their semantic API lemmas.
-/

public section

namespace Papers.arxiv_1812_09290

open Finset Matrix Cslib.Quantum
open scoped ComplexOrder

/-! ### 6. Interactive Quantum Communication Protocols (Yao–Kremer Model) -/

section QuantumProtocols

/-- One Alice-to-Bob communication step: Alice appends a fresh `l`-qubit register initialized to
`|0⟩`, applies `U` on `A × Fin (2 ^ l)`, and transfers `Fin (2 ^ l)` to Bob. -/
noncomputable def aliceStep {A B : Type} [Fintype A] (l : ℕ)
    (U : Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ)
    (ψ : EuclideanSpace ℂ (A × B)) : EuclideanSpace ℂ (A × (Fin (2 ^ l) × B)) :=
  WithLp.toLp 2 fun p ↦ ∑ a' : A, U (p.1, p.2.1) (a', ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (a', p.2.2)

/-- One Bob-to-Alice communication step: Bob appends a fresh `l`-qubit register initialized to
`|0⟩`, applies `U` on `B × Fin (2 ^ l)`, and transfers `Fin (2 ^ l)` to Alice. -/
noncomputable def bobStep {A B : Type} [Fintype B] (l : ℕ)
    (U : Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ)
    (ψ : EuclideanSpace ℂ (A × B)) : EuclideanSpace ℂ ((Fin (2 ^ l) × A) × B) :=
  WithLp.toLp 2 fun p ↦ ∑ b' : B, U (p.2, p.1.1) (b', ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (p.1.2, b')

/-- Coordinate evaluation of `aliceStep`. -/
@[simp]
theorem aliceStep_apply {A B : Type} [Fintype A] (l : ℕ)
    (U : Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ)
    (ψ : EuclideanSpace ℂ (A × B)) (a : A) (m : Fin (2 ^ l)) (b : B) :
    (aliceStep l U ψ).ofLp (a, (m, b)) =
      ∑ a' : A, U (a, m) (a', ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (a', b) := by
  unfold aliceStep; rfl

/-- Coordinate evaluation of `bobStep`. -/
@[simp]
theorem bobStep_apply {A B : Type} [Fintype B] (l : ℕ)
    (U : Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ)
    (ψ : EuclideanSpace ℂ (A × B)) (m : Fin (2 ^ l)) (a : A) (b : B) :
    (bobStep l U ψ).ofLp ((m, a), b) =
      ∑ b' : B, U (b, m) (b', ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (a, b') := by
  unfold bobStep; rfl

/-- `aliceStep` preserves the Euclidean norm when `U` is unitary. -/
theorem norm_aliceStep {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] (l : ℕ)
    {U : Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (A × Fin (2 ^ l)) ℂ)
    (ψ : EuclideanSpace ℂ (A × B)) :
    ‖aliceStep l U ψ‖ = ‖ψ‖ := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have horth : ∀ a₁ a₂ : A,
      (∑ a : A, ∑ m : Fin (2 ^ l),
        star (U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩)) *
        U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩)) = if a₁ = a₂ then 1 else 0 := fun a₁ a₂ ↦ by
    have hent := congrFun (congrFun hUU (a₁, ⟨0, Nat.two_pow_pos l⟩))
      (a₂, ⟨0, Nat.two_pow_pos l⟩)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type] using hent
  have hsq : ‖aliceStep l U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    refine Complex.ofReal_injective ?_
    have hL : ((‖aliceStep l U ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (aliceStep l U ψ) (aliceStep l U ψ) := by
      simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    have hR : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ ψ ψ := by
      simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    rw [hL, hR]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
      aliceStep_apply, Pi.star_apply, star_sum, star_mul']
    trans ∑ b : B, ∑ a₁ : A, ∑ a₂ : A,
        (∑ a : A, ∑ m : Fin (2 ^ l),
          star (U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩)) * U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩)) *
        (star (ψ.ofLp (a₁, b)) * ψ.ofLp (a₂, b))
    · simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
      trans ∑ b : B, ∑ a : A, ∑ m : Fin (2 ^ l), ∑ a₂ : A, ∑ a₁ : A,
          U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (a₂, b) *
            (star (U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩)) * star (ψ.ofLp (a₁, b)))
      · trans ∑ a : A, ∑ b : B, ∑ m : Fin (2 ^ l), ∑ a₂ : A, ∑ a₁ : A,
            U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩) * ψ.ofLp (a₂, b) *
              (star (U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩)) * star (ψ.ofLp (a₁, b)))
        · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      trans ∑ a : A, ∑ a₁ : A, ∑ a₂ : A, ∑ m : Fin (2 ^ l),
          star (U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩)) * U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩) *
            (star (ψ.ofLp (a₁, b)) * ψ.ofLp (a₂, b))
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        trans ∑ a₂ : A, ∑ a₁ : A, ∑ m : Fin (2 ^ l),
            star (U (a, m) (a₁, ⟨0, Nat.two_pow_pos l⟩)) * U (a, m) (a₂, ⟨0, Nat.two_pow_pos l⟩) *
              (star (ψ.ofLp (a₁, b)) * ψ.ofLp (a₂, b))
        · refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
        · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
    · simp_rw [horth]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single a₁ (fun a₂ _ h ↦ by simp [Ne.symm h]) (by simp)]
      simp [mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `bobStep` preserves the Euclidean norm when `U` is unitary. -/
theorem norm_bobStep {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (l : ℕ)
    {U : Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (B × Fin (2 ^ l)) ℂ)
    (ψ : EuclideanSpace ℂ (A × B)) :
    ‖bobStep l U ψ‖ = ‖ψ‖ := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have horth : ∀ b₁ b₂ : B,
      (∑ b : B, ∑ m : Fin (2 ^ l),
        star (U (b, m) (b₁, ⟨0, Nat.two_pow_pos l⟩)) *
        U (b, m) (b₂, ⟨0, Nat.two_pow_pos l⟩)) = if b₁ = b₂ then 1 else 0 := fun b₁ b₂ ↦ by
    have hent := congrFun (congrFun hUU (b₁, ⟨0, Nat.two_pow_pos l⟩))
      (b₂, ⟨0, Nat.two_pow_pos l⟩)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type] using hent
  have hsq : ‖bobStep l U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    refine Complex.ofReal_injective ?_
    have hL : ((‖bobStep l U ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (bobStep l U ψ) (bobStep l U ψ) := by
      simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    have hR : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ ψ ψ := by
      simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    rw [hL, hR]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
      bobStep_apply, Pi.star_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    trans ∑ b₁ : B, ∑ b₂ : B,
        (∑ b : B, ∑ m : Fin (2 ^ l),
          star (U (b, m) (b₁, ⟨0, Nat.two_pow_pos l⟩)) * U (b, m) (b₂, ⟨0, Nat.two_pow_pos l⟩)) *
        (star (ψ.ofLp (a, b₁)) * ψ.ofLp (a, b₂))
    · simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans ∑ b : B, ∑ b₁ : B, ∑ b₂ : B, ∑ m : Fin (2 ^ l),
          star (U (b, m) (b₁, ⟨0, Nat.two_pow_pos l⟩)) * U (b, m) (b₂, ⟨0, Nat.two_pow_pos l⟩) *
            (star (ψ.ofLp (a, b₁)) * ψ.ofLp (a, b₂))
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        trans ∑ b₂ : B, ∑ b₁ : B, ∑ m : Fin (2 ^ l),
            star (U (b, m) (b₁, ⟨0, Nat.two_pow_pos l⟩)) * U (b, m) (b₂, ⟨0, Nat.two_pow_pos l⟩) *
              (star (ψ.ofLp (a, b₁)) * ψ.ofLp (a, b₂))
        · refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
        · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm
    · simp_rw [horth]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.sum_eq_single b₁ (fun b₂ _ h ↦ by simp [Ne.symm h]) (by simp)]
      simp [mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- An interactive multi-round quantum communication protocol between Alice (holding `x : X` and
private register `A`) and Bob (holding `y : Y` and private register `B`), ending with Bob's POVM
producing an output in `R`. -/
inductive QuantumProtocol (X Y R : Type*) [Fintype R] :
    (A B : Type) → [Fintype A] → [Fintype B] → [DecidableEq A] → [DecidableEq B] → Type _ where
  /-- Protocol terminates: Bob applies POVM `meas y` to his register `B`. -/
  | finish {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (meas : Y → POVM R B) : QuantumProtocol X Y R A B
  /-- Alice appends a fresh `l`-qubit register, applies a unitary `U x` on `A × Fin (2 ^ l)`,
  and sends the `l`-qubit register to Bob. -/
  | alice {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (l : ℕ)
      (U : X → Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ)
      (hU : ∀ x, U x ∈ Matrix.unitaryGroup (A × Fin (2 ^ l)) ℂ)
      (next : QuantumProtocol X Y R A (Fin (2 ^ l) × B)) :
      QuantumProtocol X Y R A B
  /-- Bob appends a fresh `l`-qubit register, applies a unitary `U y` on `B × Fin (2 ^ l)`,
  and sends the `l`-qubit register to Alice. -/
  | bob {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (l : ℕ)
      (U : Y → Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ)
      (hU : ∀ y, U y ∈ Matrix.unitaryGroup (B × Fin (2 ^ l)) ℂ)
      (next : QuantumProtocol X Y R (Fin (2 ^ l) × A) B) :
      QuantumProtocol X Y R A B

namespace QuantumProtocol

section Operations

variable {X Y R : Type*} [Fintype R]

/-- Total number of qubits communicated across all rounds of a quantum protocol. -/
@[expose] def numQubits {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    QuantumProtocol X Y R A B → ℕ
  | .finish _ => 0
  | .alice l _ _ next => l + next.numQubits
  | .bob l _ _ next => l + next.numQubits

/-- Number of communication rounds of a quantum protocol. -/
@[expose] def numRounds {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    QuantumProtocol X Y R A B → ℕ
  | .finish _ => 0
  | .alice _ _ _ next => 1 + next.numRounds
  | .bob _ _ _ next => 1 + next.numRounds

/-- Predicate that a quantum protocol is a one-round Alice-to-Bob protocol (at most one message
from Alice to Bob, and none from Bob to Alice). -/
@[expose] def IsOneRoundAlice {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    QuantumProtocol X Y R A B → Prop
  | .finish _ => True
  | .alice _ _ _ (.finish _) => True
  | .alice _ _ _ (.alice _ _ _ _) => False
  | .alice _ _ _ (.bob _ _ _ _) => False
  | .bob _ _ _ _ => False

/-- Probability that Bob outputs `r : R` when running protocol `P` from joint state `ψ`. -/
@[expose] noncomputable def outProb {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    QuantumProtocol X Y R A B → X → Y → EuclideanSpace ℂ (A × B) → R → ℝ
  | .finish meas, _, y, ψ, r => (meas y).densityProb (partialTraceLeft (pureState ψ)) r
  | .alice l U _ next, x, y, ψ, r => next.outProb x y (aliceStep l (U x) ψ) r
  | .bob l U _ next, x, y, ψ, r => next.outProb x y (bobStep l (U y) ψ) r

/-- Output probabilities are nonnegative. -/
theorem outProb_nonneg {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : QuantumProtocol X Y R A B) (x : X) (y : Y) (ψ : EuclideanSpace ℂ (A × B)) (r : R) :
    0 ≤ P.outProb x y ψ r := by
  induction P with
  | finish meas =>
    exact (meas y).densityProb_nonneg (posSemidef_partialTraceLeft (posSemidef_pureState ψ)) r
  | alice l U _ next ih => exact ih (aliceStep l (U x) ψ)
  | bob l U _ next ih => exact ih (bobStep l (U y) ψ)

/-- Output probabilities sum to `‖ψ‖ ^ 2`. -/
theorem sum_outProb {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : QuantumProtocol X Y R A B) (x : X) (y : Y) (ψ : EuclideanSpace ℂ (A × B)) :
    ∑ r : R, P.outProb x y ψ r = ‖ψ‖ ^ 2 := by
  induction P with
  | finish meas =>
    dsimp only [outProb]
    rw [POVM.sum_densityProb, trace_partialTraceLeft, trace_pureState, Complex.ofReal_re]
  | alice l U hU next ih =>
    dsimp only [outProb]
    rw [ih, norm_aliceStep l (hU x)]
  | bob l U hU next ih =>
    dsimp only [outProb]
    rw [ih, norm_bobStep l (hU y)]

/-- Output PMF of a quantum protocol run from a unit initial state `ψ`. -/
noncomputable def outPMF {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : QuantumProtocol X Y R A B) (x : X) (y : Y) (ψ : EuclideanSpace ℂ (A × B))
    (hψ : ‖ψ‖ = 1) : PMF R :=
  PMF.ofFintype (fun r ↦ ENNReal.ofReal (P.outProb x y ψ r)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ P.outProb_nonneg x y ψ r,
      P.sum_outProb, hψ, one_pow, ENNReal.ofReal_one]

/-- Pointwise evaluation of `outPMF`. -/
@[simp]
theorem outPMF_apply {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : QuantumProtocol X Y R A B) (x : X) (y : Y) (ψ : EuclideanSpace ℂ (A × B))
    (hψ : ‖ψ‖ = 1) (r : R) :
    P.outPMF x y ψ hψ r = ENNReal.ofReal (P.outProb x y ψ r) := by
  simp [outPMF]

end Operations

/-- A bundled quantum communication scheme specifying private workspace dimensions `dA, dB > 0`
and a protocol `proto` started in the computational basis product state `|0⟩_{A} ⊗ |0⟩_{B}`. -/
structure Scheme (X Y R : Type*) [Fintype R] where
  /-- Initial private register dimension for Alice. -/
  dA : ℕ
  /-- Initial private register dimension for Bob. -/
  dB : ℕ
  /-- Alice's initial register is nonempty. -/
  hdA : 0 < dA
  /-- Bob's initial register is nonempty. -/
  hdB : 0 < dB
  /-- The interactive quantum protocol. -/
  proto : QuantumProtocol X Y R (Fin dA) (Fin dB)

section SchemeOps

variable {X Y R : Type*} [Fintype R]

/-- Initial product state `|0⟩_{Fin dA} ⊗ |0⟩_{Fin dB}` of a quantum communication scheme. -/
@[expose] noncomputable def Scheme.initState (S : Scheme X Y R) :
    EuclideanSpace ℂ (Fin S.dA × Fin S.dB) :=
  ket (⟨0, S.hdA⟩, ⟨0, S.hdB⟩)

/-- The initial state of a scheme is a unit vector. -/
theorem Scheme.norm_initState (S : Scheme X Y R) : ‖S.initState‖ = 1 :=
  norm_ket _

/-- Probability that scheme `S` outputs `r` on inputs `(x, y)`. -/
@[expose] noncomputable def Scheme.prob (S : Scheme X Y R) (x : X) (y : Y) (r : R) : ℝ :=
  S.proto.outProb x y S.initState r

/-- Total qubits communicated by scheme `S`. -/
@[expose] def Scheme.numQubits (S : Scheme X Y R) : ℕ :=
  S.proto.numQubits

/-- Number of rounds of scheme `S`. -/
@[expose] def Scheme.numRounds (S : Scheme X Y R) : ℕ :=
  S.proto.numRounds

/-- Predicate that scheme `S` is a one-round Alice-to-Bob protocol. -/
@[expose] def Scheme.IsOneRoundAlice (S : Scheme X Y R) : Prop :=
  S.proto.IsOneRoundAlice

/-- A quantum scheme solves `f` on promise domain `D` with success probability at least `p`. -/
@[expose] def Scheme.SolvesWithProb (S : Scheme X Y R) (D : Set (X × Y)) (f : X → Y → R)
    (p : ℝ) : Prop :=
  ∀ x y, (x, y) ∈ D → p ≤ S.prob x y (f x y)

/-- A quantum scheme solves `f` on promise domain `D` exactly (with certainty, probability `1`). -/
@[expose] def Scheme.SolvesExact (S : Scheme X Y R) (D : Set (X × Y)) (f : X → Y → R) : Prop :=
  ∀ x y, (x, y) ∈ D → S.prob x y (f x y) = 1

/-- Every exact quantum scheme solves the problem with probability at least `p` for any `p ≤ 1`. -/
theorem Scheme.SolvesExact.solvesWithProb {S : Scheme X Y R} {D : Set (X × Y)} {f : X → Y → R}
    (h : S.SolvesExact D f) {p : ℝ} (hp : p ≤ 1) : S.SolvesWithProb D f p :=
  fun x y hxy ↦ (h x y hxy) ▸ hp

end SchemeOps

end QuantumProtocol

/-- Exact multi-round quantum communication complexity of `f` on promise domain `D`. -/
@[expose] noncomputable def quantumCC {X Y R : Type*} [Fintype R] (D : Set (X × Y))
    (f : X → Y → R) : ℕ∞ :=
  ⨅ S : {S : QuantumProtocol.Scheme X Y R // S.SolvesExact D f}, (S.1.numQubits : ℕ∞)

/-- Exact one-round (Alice to Bob) quantum communication complexity of `f` on `D`. -/
@[expose] noncomputable def oneRoundQuantumCC {X Y R : Type*} [Fintype R] (D : Set (X × Y))
    (f : X → Y → R) : ℕ∞ :=
  ⨅ S : {S : QuantumProtocol.Scheme X Y R // S.IsOneRoundAlice ∧ S.SolvesExact D f},
    (S.1.numQubits : ℕ∞)

/-- Exact `r`-round quantum communication complexity of `f` on `D`. -/
@[expose] noncomputable def rRoundQuantumCC {X Y R : Type*} [Fintype R] (r : ℕ) (D : Set (X × Y))
    (f : X → Y → R) : ℕ∞ :=
  ⨅ S : {S : QuantumProtocol.Scheme X Y R // S.numRounds ≤ r ∧ S.SolvesExact D f},
    (S.1.numQubits : ℕ∞)

/-- Multi-round quantum CC is at most one-round quantum CC. -/
theorem quantumCC_le_oneRoundQuantumCC {X Y R : Type*} [Fintype R] (D : Set (X × Y))
    (f : X → Y → R) : quantumCC D f ≤ oneRoundQuantumCC D f :=
  le_iInf fun ⟨S, _, hsol⟩ ↦ iInf_le_of_le ⟨S, hsol⟩ le_rfl

/-- Multi-round quantum CC is at most `r`-round quantum CC. -/
theorem quantumCC_le_rRoundQuantumCC {X Y R : Type*} [Fintype R] (r : ℕ) (D : Set (X × Y))
    (f : X → Y → R) : quantumCC D f ≤ rRoundQuantumCC r D f :=
  le_iInf fun ⟨S, _, hsol⟩ ↦ iInf_le_of_le ⟨S, hsol⟩ le_rfl

/-- Upper bound on `quantumCC` from an explicit scheme. -/
theorem quantumCC_le_of_scheme {X Y R : Type*} [Fintype R] {D : Set (X × Y)} {f : X → Y → R}
    (S : QuantumProtocol.Scheme X Y R) (h : S.SolvesExact D f) :
    quantumCC D f ≤ S.numQubits :=
  iInf_le (fun q : {q : QuantumProtocol.Scheme X Y R // q.SolvesExact D f} ↦ (q.1.numQubits : ℕ∞))
    ⟨S, h⟩

/-- Upper bound on `oneRoundQuantumCC` from an explicit one-round scheme. -/
theorem oneRoundQuantumCC_le_of_scheme {X Y R : Type*} [Fintype R] {D : Set (X × Y)}
    {f : X → Y → R} (S : QuantumProtocol.Scheme X Y R) (h1 : S.IsOneRoundAlice)
    (h : S.SolvesExact D f) : oneRoundQuantumCC D f ≤ S.numQubits :=
  iInf_le
    (fun q : {q : QuantumProtocol.Scheme X Y R // q.IsOneRoundAlice ∧ q.SolvesExact D f} ↦
      (q.1.numQubits : ℕ∞))
    ⟨S, h1, h⟩

/-- Upper bound on `rRoundQuantumCC` from an explicit `r`-round scheme. -/
theorem rRoundQuantumCC_le_of_scheme {X Y R : Type*} [Fintype R] {r : ℕ} {D : Set (X × Y)}
    {f : X → Y → R} (S : QuantumProtocol.Scheme X Y R) (hr : S.numRounds ≤ r)
    (h : S.SolvesExact D f) : rRoundQuantumCC r D f ≤ S.numQubits :=
  iInf_le
    (fun q : {q : QuantumProtocol.Scheme X Y R // q.numRounds ≤ r ∧ q.SolvesExact D f} ↦
      (q.1.numQubits : ℕ∞))
    ⟨S, hr, h⟩

end QuantumProtocols


section QuantumProtocolAPI

variable {X Y R : Type*} [Fintype R]

@[simp]
theorem QuantumProtocol.outProb_finish {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (meas : Y → POVM R B) (x : X) (y : Y)
    (ψ : EuclideanSpace ℂ (A × B)) (r : R) :
    (QuantumProtocol.finish meas).outProb x y ψ r =
      (meas y).densityProb (partialTraceLeft (pureState ψ)) r :=
  rfl

@[simp]
theorem QuantumProtocol.outProb_alice {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (l : ℕ)
    (U : X → Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (A × Fin (2 ^ l)) ℂ)
    (next : QuantumProtocol X Y R A (Fin (2 ^ l) × B)) (x : X) (y : Y)
    (ψ : EuclideanSpace ℂ (A × B)) (r : R) :
    (QuantumProtocol.alice l U hU next).outProb x y ψ r =
      next.outProb x y (aliceStep l (U x) ψ) r :=
  rfl

@[simp]
theorem QuantumProtocol.outProb_bob {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (l : ℕ)
    (U : Y → Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ)
    (hU : ∀ y, U y ∈ Matrix.unitaryGroup (B × Fin (2 ^ l)) ℂ)
    (next : QuantumProtocol X Y R (Fin (2 ^ l) × A) B) (x : X) (y : Y)
    (ψ : EuclideanSpace ℂ (A × B)) (r : R) :
    (QuantumProtocol.bob l U hU next).outProb x y ψ r =
      next.outProb x y (bobStep l (U y) ψ) r :=
  rfl

@[simp]
theorem QuantumProtocol.numQubits_finish {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (meas : Y → POVM R B) :
    (QuantumProtocol.finish (X := X) (A := A) meas).numQubits = 0 :=
  rfl

@[simp]
theorem QuantumProtocol.numQubits_alice {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (l : ℕ)
    (U : X → Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (A × Fin (2 ^ l)) ℂ)
    (next : QuantumProtocol X Y R A (Fin (2 ^ l) × B)) :
    (QuantumProtocol.alice l U hU next).numQubits = l + next.numQubits :=
  rfl

@[simp]
theorem QuantumProtocol.numQubits_bob {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (l : ℕ)
    (U : Y → Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ)
    (hU : ∀ y, U y ∈ Matrix.unitaryGroup (B × Fin (2 ^ l)) ℂ)
    (next : QuantumProtocol X Y R (Fin (2 ^ l) × A) B) :
    (QuantumProtocol.bob l U hU next).numQubits = l + next.numQubits :=
  rfl

@[simp]
theorem QuantumProtocol.numRounds_finish {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (meas : Y → POVM R B) :
    (QuantumProtocol.finish (X := X) (A := A) meas).numRounds = 0 :=
  rfl

@[simp]
theorem QuantumProtocol.numRounds_alice {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (l : ℕ)
    (U : X → Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (A × Fin (2 ^ l)) ℂ)
    (next : QuantumProtocol X Y R A (Fin (2 ^ l) × B)) :
    (QuantumProtocol.alice l U hU next).numRounds = 1 + next.numRounds :=
  rfl

@[simp]
theorem QuantumProtocol.numRounds_bob {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (l : ℕ)
    (U : Y → Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ)
    (hU : ∀ y, U y ∈ Matrix.unitaryGroup (B × Fin (2 ^ l)) ℂ)
    (next : QuantumProtocol X Y R (Fin (2 ^ l) × A) B) :
    (QuantumProtocol.bob l U hU next).numRounds = 1 + next.numRounds :=
  rfl

@[simp]
theorem QuantumProtocol.isOneRoundAlice_finish {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (meas : Y → POVM R B) :
    (QuantumProtocol.finish (X := X) (A := A) meas).IsOneRoundAlice :=
  trivial

@[simp]
theorem QuantumProtocol.isOneRoundAlice_alice_finish {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (l : ℕ)
    (U : X → Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (A × Fin (2 ^ l)) ℂ)
    (meas : Y → POVM R (Fin (2 ^ l) × B)) :
    (QuantumProtocol.alice l U hU (.finish meas)).IsOneRoundAlice :=
  trivial

@[simp]
theorem QuantumProtocol.isOneRoundAlice_alice_alice {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (l l' : ℕ)
    (U : X → Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (A × Fin (2 ^ l)) ℂ)
    (U' : X → Matrix (A × Fin (2 ^ l')) (A × Fin (2 ^ l')) ℂ)
    (hU' : ∀ x, U' x ∈ Matrix.unitaryGroup (A × Fin (2 ^ l')) ℂ)
    (next : QuantumProtocol X Y R A (Fin (2 ^ l') × (Fin (2 ^ l) × B))) :
    ¬ (QuantumProtocol.alice l U hU (.alice l' U' hU' next)).IsOneRoundAlice :=
  id

@[simp]
theorem QuantumProtocol.isOneRoundAlice_alice_bob {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (l l' : ℕ)
    (U : X → Matrix (A × Fin (2 ^ l)) (A × Fin (2 ^ l)) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (A × Fin (2 ^ l)) ℂ)
    (U' : Y → Matrix ((Fin (2 ^ l) × B) × Fin (2 ^ l')) ((Fin (2 ^ l) × B) × Fin (2 ^ l')) ℂ)
    (hU' : ∀ y, U' y ∈ Matrix.unitaryGroup ((Fin (2 ^ l) × B) × Fin (2 ^ l')) ℂ)
    (next : QuantumProtocol X Y R (Fin (2 ^ l') × A) (Fin (2 ^ l) × B)) :
    ¬ (QuantumProtocol.alice l U hU (.bob l' U' hU' next)).IsOneRoundAlice :=
  id

@[simp]
theorem QuantumProtocol.isOneRoundAlice_bob {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (l : ℕ)
    (U : Y → Matrix (B × Fin (2 ^ l)) (B × Fin (2 ^ l)) ℂ)
    (hU : ∀ y, U y ∈ Matrix.unitaryGroup (B × Fin (2 ^ l)) ℂ)
    (next : QuantumProtocol X Y R (Fin (2 ^ l) × A) B) :
    ¬ (QuantumProtocol.bob l U hU next).IsOneRoundAlice :=
  id

theorem QuantumProtocol.Scheme.initState_eq_ket (S : QuantumProtocol.Scheme X Y R) :
    S.initState = ket (⟨0, S.hdA⟩, ⟨0, S.hdB⟩) :=
  rfl

theorem QuantumProtocol.Scheme.prob_eq_outProb (S : QuantumProtocol.Scheme X Y R)
    (x : X) (y : Y) (r : R) :
    S.prob x y r = S.proto.outProb x y S.initState r :=
  rfl

theorem QuantumProtocol.Scheme.numQubits_eq (S : QuantumProtocol.Scheme X Y R) :
    S.numQubits = S.proto.numQubits :=
  rfl

theorem QuantumProtocol.Scheme.numRounds_eq (S : QuantumProtocol.Scheme X Y R) :
    S.numRounds = S.proto.numRounds :=
  rfl

theorem QuantumProtocol.Scheme.isOneRoundAlice_iff (S : QuantumProtocol.Scheme X Y R) :
    S.IsOneRoundAlice ↔ S.proto.IsOneRoundAlice :=
  Iff.rfl

end QuantumProtocolAPI

end Papers.arxiv_1812_09290
