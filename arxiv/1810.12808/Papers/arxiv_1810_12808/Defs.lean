module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. Doriguello, Ashley Montanaro,
   "Quantum sketching protocols for Hamming distance and beyond", arXiv:1810.12808,
   https://arxiv.org/abs/1810.12808, DOI: https://doi.org/10.1103/PhysRevA.99.062331. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.InformationTheory.Hamming
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Core Definitions for Quantum Sketching Protocols

Core definitions for the formalization of João F. Doriguello and Ashley Montanaro,
*Quantum sketching protocols for Hamming distance and beyond* (`arXiv:1810.12808`).

## Main definitions

- `QubitReg`: computational basis type `Fin q → Bool` of a `q`-qubit quantum register.
- `QuantumSMPProtocol`: simultaneous message passing (SMP) quantum communication protocol
  with private randomness (modeled via product density matrices `ρA x ⊗ₖ ρB y` and a referee
  POVM with finite outcome space decoded into the target output type).
- `OneWayQuantumProtocol`: one-way quantum communication protocol from Alice to Bob, together
  with its minimum qubit complexity `oneWayQuantumCC` (`Q¹(f)`).
- `RelApprox`, `HamApprox`, `GraphDistApprox`, `ModApprox`, `GreaterThanRel`, `L1VecApprox`:
  the communication problems `HAM_ε`, `DIS_ε[G]`, `MOD_ε`, `GT`, and quantized `ℓ₁` distance.
- `ScaleEmbedding`, `IsL1Graph`, `IsPartialCube`, `IsGraphConvex`, `closerSet`: graph metric
  notions from Section 3 and the Appendix.
-/

public section

namespace Papers.arxiv_1810_12808

open Cslib.Quantum Matrix
open scoped Kronecker ComplexOrder

/-! ### Quantum register and communication models -/

/-- The computational basis index type of a `q`-qubit quantum register, of cardinality `2 ^ q`. -/
abbrev QubitReg (q : ℕ) : Type := Fin q → Bool

/-- Cardinality of a `q`-qubit register's computational basis: `|QubitReg q| = 2 ^ q`. -/
theorem card_qubitReg (q : ℕ) : Fintype.card (QubitReg q) = 2 ^ q := by
  simp [QubitReg]

/-- A tensor product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (ρ ⊗ₖ σ) := by
  classical
  refine ⟨hρ.posSemidef.kronecker hσ.posSemidef, ?_⟩
  rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]

/-- A pure state on a product register equals the Kronecker product of the pure states. -/
theorem pureState_prodState {ι κ : Type*}
    (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    pureState (prodState ψ φ) = pureState ψ ⊗ₖ pureState φ := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul]
  ring

/-- A quantum communication protocol in the simultaneous message passing (SMP) model with
private randomness (and no shared randomness or entanglement).

Alice maps her input `x : X` to a `qubitsA`-qubit density matrix `stateA x`, Bob independently
maps his input `y : Y` to a `qubitsB`-qubit density matrix `stateB y`, and the referee applies a
quantum measurement (`POVM`) on the joint product state `stateA x ⊗ₖ stateB y` and classically
decodes the outcome into `Z`. -/
structure QuantumSMPProtocol (X Y Z : Type*) where
  /-- Number of qubits transmitted by Alice to the referee. -/
  qubitsA : ℕ
  /-- Number of qubits transmitted by Bob to the referee. -/
  qubitsB : ℕ
  /-- Finite measurement outcome space of the referee's POVM. -/
  Outcome : Type
  /-- Finiteness of the referee's measurement outcome space. -/
  [fintypeOutcome : Fintype Outcome]
  /-- Quantum state (density matrix) prepared by Alice on input `x`. -/
  stateA : X → Matrix (QubitReg qubitsA) (QubitReg qubitsA) ℂ
  /-- Validity of Alice's density matrices. -/
  isDensityA : ∀ x, IsDensityMatrix (stateA x)
  /-- Quantum state (density matrix) prepared by Bob on input `y`. -/
  stateB : Y → Matrix (QubitReg qubitsB) (QubitReg qubitsB) ℂ
  /-- Validity of Bob's density matrices. -/
  isDensityB : ∀ y, IsDensityMatrix (stateB y)
  /-- Joint quantum measurement performed by the referee on Alice's and Bob's messages. -/
  referee : POVM Outcome (QubitReg qubitsA × QubitReg qubitsB)
  /-- Classical post-processing map from measurement outcomes to the output type `Z`. -/
  decode : Outcome → Z

instance instFintypeOutcomeSMP {X Y Z : Type*} (P : QuantumSMPProtocol X Y Z) :
    Fintype P.Outcome :=
  P.fintypeOutcome

/-- Total number of qubits communicated by Alice and Bob in an SMP protocol. -/
def QuantumSMPProtocol.totalQubits {X Y Z : Type*} (P : QuantumSMPProtocol X Y Z) : ℕ :=
  P.qubitsA + P.qubitsB

/-- Total qubit cost equals Alice's qubits plus Bob's qubits. -/
theorem QuantumSMPProtocol.totalQubits_eq {X Y Z : Type*} (P : QuantumSMPProtocol X Y Z) :
    P.totalQubits = P.qubitsA + P.qubitsB := by
  rfl

/-- Output distribution of an SMP protocol on inputs `(x, y)`. -/
noncomputable def QuantumSMPProtocol.outputDist {X Y Z : Type*}
    (P : QuantumSMPProtocol X Y Z) (x : X) (y : Y) : PMF Z :=
  (P.referee.measureDensity (P.stateA x ⊗ₖ P.stateB y)
    (isDensityMatrix_kronecker (P.isDensityA x) (P.isDensityB y))).map P.decode

/-- Characterization of `QuantumSMPProtocol.outputDist` as the decoded referee measurement. -/
theorem QuantumSMPProtocol.outputDist_eq_map_measureDensity {X Y Z : Type*}
    (P : QuantumSMPProtocol X Y Z) (x : X) (y : Y) :
    P.outputDist x y =
      (P.referee.measureDensity (P.stateA x ⊗ₖ P.stateB y)
        (isDensityMatrix_kronecker (P.isDensityA x) (P.isDensityB y))).map P.decode := by rfl

/-- Failure probability of an SMP protocol with respect to a target relation `R` on `(x, y)`. -/
noncomputable def QuantumSMPProtocol.failProb {X Y Z : Type*}
    (P : QuantumSMPProtocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) : ℝ :=
  ((P.outputDist x y).toOuterMeasure {z | ¬ R x y z}).toReal

/-- Characterization of `QuantumSMPProtocol.failProb` as an outer-measure probability. -/
theorem QuantumSMPProtocol.failProb_eq {X Y Z : Type*}
    (P : QuantumSMPProtocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) :
    P.failProb R x y = ((P.outputDist x y).toOuterMeasure {z | ¬ R x y z}).toReal := by rfl

/-- An SMP protocol solves the relation `R` with failure probability at most `δ`. -/
def QuantumSMPProtocol.Solves {X Y Z : Type*}
    (P : QuantumSMPProtocol X Y Z) (R : X → Y → Z → Prop) (δ : ℝ) : Prop :=
  ∀ x y, P.failProb R x y ≤ δ

/-- Characterization of `QuantumSMPProtocol.Solves`. -/
theorem QuantumSMPProtocol.solves_iff {X Y Z : Type*}
    (P : QuantumSMPProtocol X Y Z) (R : X → Y → Z → Prop) (δ : ℝ) :
    P.Solves R δ ↔ ∀ x y, P.failProb R x y ≤ δ := by rfl

/-- Construct a pure-state quantum SMP protocol from unit state vectors for Alice and Bob. -/
noncomputable def QuantumSMPProtocol.ofPure {X Y Z : Type*} (qA qB : ℕ)
    (Ω : Type) [Fintype Ω]
    (ψA : X → EuclideanSpace ℂ (QubitReg qA)) (hA : ∀ x, ‖ψA x‖ = 1)
    (ψB : Y → EuclideanSpace ℂ (QubitReg qB)) (hB : ∀ y, ‖ψB y‖ = 1)
    (M : POVM Ω (QubitReg qA × QubitReg qB)) (decode : Ω → Z) :
    QuantumSMPProtocol X Y Z where
  qubitsA := qA
  qubitsB := qB
  Outcome := Ω
  stateA x := pureState (ψA x)
  isDensityA x := isDensityMatrix_pureState (hA x)
  stateB y := pureState (ψB y)
  isDensityB y := isDensityMatrix_pureState (hB y)
  referee := M
  decode := decode

@[simp]
theorem QuantumSMPProtocol.qubitsA_ofPure {X Y Z : Type*} (qA qB : ℕ)
    (Ω : Type) [Fintype Ω]
    (ψA : X → EuclideanSpace ℂ (QubitReg qA)) (hA : ∀ x, ‖ψA x‖ = 1)
    (ψB : Y → EuclideanSpace ℂ (QubitReg qB)) (hB : ∀ y, ‖ψB y‖ = 1)
    (M : POVM Ω (QubitReg qA × QubitReg qB)) (decode : Ω → Z) :
    (QuantumSMPProtocol.ofPure qA qB Ω ψA hA ψB hB M decode).qubitsA = qA := by rfl

@[simp]
theorem QuantumSMPProtocol.qubitsB_ofPure {X Y Z : Type*} (qA qB : ℕ)
    (Ω : Type) [Fintype Ω]
    (ψA : X → EuclideanSpace ℂ (QubitReg qA)) (hA : ∀ x, ‖ψA x‖ = 1)
    (ψB : Y → EuclideanSpace ℂ (QubitReg qB)) (hB : ∀ y, ‖ψB y‖ = 1)
    (M : POVM Ω (QubitReg qA × QubitReg qB)) (decode : Ω → Z) :
    (QuantumSMPProtocol.ofPure qA qB Ω ψA hA ψB hB M decode).qubitsB = qB := by rfl

/-- The output distribution of a pure-state SMP protocol equals the mapped POVM measurement on
the product pure state `prodState (ψA x) (ψB y)`. -/
theorem QuantumSMPProtocol.outputDist_ofPure {X Y Z : Type*} (qA qB : ℕ)
    (Ω : Type) [Fintype Ω]
    (ψA : X → EuclideanSpace ℂ (QubitReg qA)) (hA : ∀ x, ‖ψA x‖ = 1)
    (ψB : Y → EuclideanSpace ℂ (QubitReg qB)) (hB : ∀ y, ‖ψB y‖ = 1)
    (M : POVM Ω (QubitReg qA × QubitReg qB)) (decode : Ω → Z) (x : X) (y : Y) :
    (QuantumSMPProtocol.ofPure qA qB Ω ψA hA ψB hB M decode).outputDist x y =
      (M.measure (prodState (ψA x) (ψB y))
        (by rw [norm_prodState, hA x, hB y, mul_one])).map decode := by
  unfold QuantumSMPProtocol.outputDist QuantumSMPProtocol.ofPure
  dsimp only
  have hprod : pureState (ψA x) ⊗ₖ pureState (ψB y) = pureState (prodState (ψA x) (ψB y)) :=
    (pureState_prodState (ψA x) (ψB y)).symm
  congr 1
  ext ω
  simp only [POVM.measureDensity_apply, POVM.measure_apply, hprod, POVM.densityProb_pureState]

/-- Post-processing the classical output of an SMP protocol preserves its qubit cost. -/
def QuantumSMPProtocol.map {X Y Z Z' : Type*} (P : QuantumSMPProtocol X Y Z) (f : Z → Z') :
    QuantumSMPProtocol X Y Z' where
  qubitsA := P.qubitsA
  qubitsB := P.qubitsB
  Outcome := P.Outcome
  stateA := P.stateA
  isDensityA := P.isDensityA
  stateB := P.stateB
  isDensityB := P.isDensityB
  referee := P.referee
  decode := f ∘ P.decode

@[simp]
theorem QuantumSMPProtocol.qubitsA_map {X Y Z Z' : Type*}
    (P : QuantumSMPProtocol X Y Z) (f : Z → Z') : (P.map f).qubitsA = P.qubitsA := by rfl

@[simp]
theorem QuantumSMPProtocol.qubitsB_map {X Y Z Z' : Type*}
    (P : QuantumSMPProtocol X Y Z) (f : Z → Z') : (P.map f).qubitsB = P.qubitsB := by rfl

@[simp]
theorem QuantumSMPProtocol.totalQubits_map {X Y Z Z' : Type*}
    (P : QuantumSMPProtocol X Y Z) (f : Z → Z') : (P.map f).totalQubits = P.totalQubits := by rfl

/-- Mapping an SMP protocol maps its output distribution. -/
theorem QuantumSMPProtocol.outputDist_map {X Y Z Z' : Type*}
    (P : QuantumSMPProtocol X Y Z) (f : Z → Z') (x : X) (y : Y) :
    (P.map f).outputDist x y = (P.outputDist x y).map f := by
  simp only [QuantumSMPProtocol.outputDist, QuantumSMPProtocol.map, PMF.map_comp]
  rfl

/-- Precomposing an SMP protocol's inputs preserves its qubit cost and output distributions. -/
def QuantumSMPProtocol.comap {X X' Y Y' Z : Type*}
    (P : QuantumSMPProtocol X Y Z) (gA : X' → X) (gB : Y' → Y) :
    QuantumSMPProtocol X' Y' Z where
  qubitsA := P.qubitsA
  qubitsB := P.qubitsB
  Outcome := P.Outcome
  stateA x' := P.stateA (gA x')
  isDensityA x' := P.isDensityA (gA x')
  stateB y' := P.stateB (gB y')
  isDensityB y' := P.isDensityB (gB y')
  referee := P.referee
  decode := P.decode

@[simp]
theorem QuantumSMPProtocol.qubitsA_comap {X X' Y Y' Z : Type*}
    (P : QuantumSMPProtocol X Y Z) (gA : X' → X) (gB : Y' → Y) :
    (P.comap gA gB).qubitsA = P.qubitsA := by rfl

@[simp]
theorem QuantumSMPProtocol.qubitsB_comap {X X' Y Y' Z : Type*}
    (P : QuantumSMPProtocol X Y Z) (gA : X' → X) (gB : Y' → Y) :
    (P.comap gA gB).qubitsB = P.qubitsB := by rfl

@[simp]
theorem QuantumSMPProtocol.totalQubits_comap {X X' Y Y' Z : Type*}
    (P : QuantumSMPProtocol X Y Z) (gA : X' → X) (gB : Y' → Y) :
    (P.comap gA gB).totalQubits = P.totalQubits := by rfl

/-- Output distribution of a precomposed SMP protocol. -/
theorem QuantumSMPProtocol.outputDist_comap {X X' Y Y' Z : Type*}
    (P : QuantumSMPProtocol X Y Z) (gA : X' → X) (gB : Y' → Y) (x' : X') (y' : Y') :
    (P.comap gA gB).outputDist x' y' = P.outputDist (gA x') (gB y') := by
  simp only [QuantumSMPProtocol.outputDist, QuantumSMPProtocol.comap]
  rfl

/-- A one-way quantum communication protocol from Alice to Bob (without shared entanglement).

Alice maps her input `x : X` to a `qubits`-qubit density matrix `state x` and sends it to Bob.
Bob uses his input `y : Y` to choose a quantum measurement `measure y` on the received message
and classically decodes the outcome into `Z`. -/
structure OneWayQuantumProtocol (X Y Z : Type*) where
  /-- Number of qubits transmitted from Alice to Bob. -/
  qubits : ℕ
  /-- Finite measurement outcome space of Bob's POVMs. -/
  Outcome : Type
  /-- Finiteness of Bob's measurement outcome space. -/
  [fintypeOutcome : Fintype Outcome]
  /-- Quantum state (density matrix) prepared by Alice on input `x`. -/
  state : X → Matrix (QubitReg qubits) (QubitReg qubits) ℂ
  /-- Validity of Alice's density matrices. -/
  isDensity : ∀ x, IsDensityMatrix (state x)
  /-- Quantum measurement chosen by Bob on input `y`. -/
  measure : Y → POVM Outcome (QubitReg qubits)
  /-- Classical decoding map applied by Bob to his input and measurement outcome. -/
  decode : Y → Outcome → Z

instance instFintypeOutcomeOneWay {X Y Z : Type*} (P : OneWayQuantumProtocol X Y Z) :
    Fintype P.Outcome :=
  P.fintypeOutcome

/-- Output distribution of a one-way quantum communication protocol on inputs `(x, y)`. -/
noncomputable def OneWayQuantumProtocol.outputDist {X Y Z : Type*}
    (P : OneWayQuantumProtocol X Y Z) (x : X) (y : Y) : PMF Z :=
  ((P.measure y).measureDensity (P.state x) (P.isDensity x)).map (P.decode y)

/-- Characterization of `OneWayQuantumProtocol.outputDist` as the decoded measurement. -/
theorem OneWayQuantumProtocol.outputDist_eq_map_measureDensity {X Y Z : Type*}
    (P : OneWayQuantumProtocol X Y Z) (x : X) (y : Y) :
    P.outputDist x y =
      ((P.measure y).measureDensity (P.state x) (P.isDensity x)).map (P.decode y) := by rfl

/-- Failure probability of a one-way quantum protocol with respect to a relation `R`. -/
noncomputable def OneWayQuantumProtocol.failProb {X Y Z : Type*}
    (P : OneWayQuantumProtocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) : ℝ :=
  ((P.outputDist x y).toOuterMeasure {z | ¬ R x y z}).toReal

/-- Characterization of `OneWayQuantumProtocol.failProb`. -/
theorem OneWayQuantumProtocol.failProb_eq {X Y Z : Type*}
    (P : OneWayQuantumProtocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) :
    P.failProb R x y = ((P.outputDist x y).toOuterMeasure {z | ¬ R x y z}).toReal := by rfl

/-- A one-way quantum protocol solves the relation `R` with failure probability at most `δ`. -/
def OneWayQuantumProtocol.Solves {X Y Z : Type*}
    (P : OneWayQuantumProtocol X Y Z) (R : X → Y → Z → Prop) (δ : ℝ) : Prop :=
  ∀ x y, P.failProb R x y ≤ δ

/-- Characterization of `OneWayQuantumProtocol.Solves`. -/
theorem OneWayQuantumProtocol.solves_iff {X Y Z : Type*}
    (P : OneWayQuantumProtocol X Y Z) (R : X → Y → Z → Prop) (δ : ℝ) :
    P.Solves R δ ↔ ∀ x y, P.failProb R x y ≤ δ := by rfl

/-- One-way quantum communication complexity `Q¹_δ(R)`: the minimum number of qubits sent by a
one-way quantum protocol solving `R` with failure probability at most `δ`. -/
noncomputable def oneWayQuantumCC {X Y Z : Type*} (R : X → Y → Z → Prop) (δ : ℝ) : ℕ :=
  sInf {q : ℕ | ∃ P : OneWayQuantumProtocol X Y Z, P.qubits = q ∧ P.Solves R δ}

/-- Upper bound on `oneWayQuantumCC` from any explicit solving protocol. -/
theorem oneWayQuantumCC_le {X Y Z : Type*} {R : X → Y → Z → Prop} {δ : ℝ}
    (P : OneWayQuantumProtocol X Y Z) (hP : P.Solves R δ) :
    oneWayQuantumCC R δ ≤ P.qubits :=
  Nat.sInf_le ⟨P, rfl, hP⟩

/-- Lower bound on `oneWayQuantumCC` when every solving protocol uses at least `k` qubits. -/
theorem le_oneWayQuantumCC {X Y Z : Type*} {R : X → Y → Z → Prop} {δ : ℝ} {k : ℕ}
    (hEx : ∃ P : OneWayQuantumProtocol X Y Z, P.Solves R δ)
    (hLb : ∀ P : OneWayQuantumProtocol X Y Z, P.Solves R δ → k ≤ P.qubits) :
    k ≤ oneWayQuantumCC R δ := by
  obtain ⟨P₀, hP₀⟩ := hEx
  exact le_csInf ⟨P₀.qubits, P₀, rfl, hP₀⟩ (fun _ ⟨P, hq, hP⟩ ↦ hq ▸ hLb P hP)

/-- Local POVM induced on system `A` when Bob attaches a fixed local density matrix `σ` on
system `B` and measures the joint system `A × B` with a POVM `M`. -/
noncomputable def localAttachPOVM {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : POVM Ω (ι × κ)) (σ : Matrix κ κ ℂ)
    (hσ : IsDensityMatrix σ) : POVM Ω ι where
  effect ω := partialTraceRight (M.effect ω * ((1 : Matrix ι ι ℂ) ⊗ₖ σ))
  posSemidef ω := by
    open scoped MatrixOrder in
    obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.posSemidef.nonneg
    have hσL : σ = Lᴴ * L := by rwa [star_eq_conjTranspose] at hL
    have hconj : partialTraceRight (M.effect ω * ((1 : Matrix ι ι ℂ) ⊗ₖ σ)) =
        partialTraceRight (((1 : Matrix ι ι ℂ) ⊗ₖ L) * M.effect ω *
          ((1 : Matrix ι ι ℂ) ⊗ₖ L)ᴴ) := by
      ext i₁ i₂
      simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, hσL]
      have h1 : (∑ k, ∑ i', ∑ k',
          M.effect ω (i₁, k) (i', k') * ((if i' = i₂ then (1 : ℂ) else 0) *
            ∑ j, Lᴴ k' j * L j k)) =
          ∑ k, ∑ k', ∑ j, M.effect ω (i₁, k) (i₂, k') * (Lᴴ k' j * L j k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single i₂ (fun i' _ hi' ↦ by simp [hi']) (by simp)]
        simp only [ite_true, one_mul, Finset.mul_sum]
      have h2 : (∑ k, ∑ i', ∑ k',
          (∑ i'', ∑ k'', ((if i₁ = i'' then (1 : ℂ) else 0) * L k k'') *
            M.effect ω (i'', k'') (i', k')) *
          ((if i' = i₂ then (1 : ℂ) else 0) * Lᴴ k' k)) =
          ∑ k, ∑ k', ∑ k'', L k k'' * M.effect ω (i₁, k'') (i₂, k') * Lᴴ k' k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single i₂ (fun i' _ hi' ↦ by simp [hi']) (by simp)]
        simp only [ite_true, one_mul]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [Finset.sum_eq_single i₁ (fun i'' _ hi'' ↦ by simp [Ne.symm hi'']) (by simp)]
        simp only [ite_true, one_mul, Finset.sum_mul]
      rw [h1, h2]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext k'
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hconj]
    exact posSemidef_partialTraceRight
      ((M.posSemidef ω).mul_mul_conjTranspose_same ((1 : Matrix ι ι ℂ) ⊗ₖ L))
  sum_effect := by
    rw [← partialTraceRight_sum, ← Finset.sum_mul, M.sum_effect, Matrix.one_mul,
      partialTraceRight_kronecker, hσ.trace_eq_one, one_smul]

/-- The outcome probability of `localAttachPOVM M σ` on `ρ` equals the outcome probability of
`M` on the product state `ρ ⊗ₖ σ`. -/
theorem localAttachPOVM_densityProb {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : POVM Ω (ι × κ)) (σ : Matrix κ κ ℂ)
    (hσ : IsDensityMatrix σ) (ρ : Matrix ι ι ℂ) (ω : Ω) :
    (localAttachPOVM M σ hσ).densityProb ρ ω = M.densityProb (ρ ⊗ₖ σ) ω := by
  rw [POVM.densityProb, POVM.densityProb]
  unfold localAttachPOVM
  dsimp only
  refine congrArg Complex.re ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceRight_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  have hlhs : (∑ i : ι, ∑ j : ι, (∑ k : κ, ∑ i' : ι, ∑ k' : κ,
      M.effect ω (i, k) (i', k') * ((if i' = j then (1 : ℂ) else 0) * σ k' k)) * ρ j i) =
      ∑ i : ι, ∑ k : κ, ∑ j : ι, ∑ k' : κ, M.effect ω (i, k) (j, k') * (ρ j i * σ k' k) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner (j : ι) : (∑ k : κ, ∑ i' : ι, ∑ k' : κ,
        M.effect ω (i, k) (i', k') * ((if i' = j then (1 : ℂ) else 0) * σ k' k)) * ρ j i =
        ∑ k : κ, ∑ k' : κ, M.effect ω (i, k) (j, k') * (ρ j i * σ k' k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single j (fun i' _ hi' ↦ by simp [hi']) (by simp)]
      simp only [ite_true, one_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k' _ ↦ by ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
  exact hlhs

/-- Every quantum SMP protocol yields a one-way quantum protocol with the exact same output
distributions and qubit cost `P.qubitsA ≤ P.totalQubits` (Alice sends her state to Bob, who
locally prepares `P.stateB y` and applies `P.referee`). -/
noncomputable def QuantumSMPProtocol.toOneWay {X Y Z : Type*}
    (P : QuantumSMPProtocol X Y Z) : OneWayQuantumProtocol X Y Z where
  qubits := P.qubitsA
  Outcome := P.Outcome
  state := P.stateA
  isDensity := P.isDensityA
  measure y := localAttachPOVM P.referee (P.stateB y) (P.isDensityB y)
  decode _ := P.decode

@[simp]
theorem QuantumSMPProtocol.qubits_toOneWay {X Y Z : Type*}
    (P : QuantumSMPProtocol X Y Z) : P.toOneWay.qubits = P.qubitsA := by rfl

/-- `QuantumSMPProtocol.toOneWay` preserves the output distribution identically. -/
theorem QuantumSMPProtocol.outputDist_toOneWay {X Y Z : Type*}
    (P : QuantumSMPProtocol X Y Z) (x : X) (y : Y) :
    P.toOneWay.outputDist x y = P.outputDist x y := by
  unfold OneWayQuantumProtocol.outputDist QuantumSMPProtocol.outputDist QuantumSMPProtocol.toOneWay
  dsimp only
  congr 1
  ext ω
  simp only [POVM.measureDensity_apply, localAttachPOVM_densityProb]

/-- If an SMP protocol solves `R` with error `δ`, then its induced one-way protocol solves `R`
with error `δ` using at most `P.totalQubits` qubits. -/
theorem QuantumSMPProtocol.Solves.toOneWay {X Y Z : Type*} {P : QuantumSMPProtocol X Y Z}
    {R : X → Y → Z → Prop} {δ : ℝ} (hP : P.Solves R δ) :
    P.toOneWay.Solves R δ := by
  intro x y
  unfold OneWayQuantumProtocol.failProb
  rw [P.outputDist_toOneWay x y]
  exact hP x y

/-! ### Communication problem relations -/

/-- Relative error approximation relation: `(1 - ε) * d x y ≤ est ≤ (1 + ε) * d x y`. -/
def RelApprox {X Y : Type*} (d : X → Y → ℝ) (ε : ℝ) (x : X) (y : Y) (est : ℝ) : Prop :=
  (1 - ε) * d x y ≤ est ∧ est ≤ (1 + ε) * d x y

/-- Characterization of `RelApprox`. -/
theorem relApprox_iff {X Y : Type*} {d : X → Y → ℝ} {ε : ℝ} {x : X} {y : Y} {est : ℝ} :
    RelApprox d ε x y est ↔ (1 - ε) * d x y ≤ est ∧ est ≤ (1 + ε) * d x y := by rfl

/-- `HAM_ε` (Section 2): approximating the Hamming distance between `n`-bit strings up to
relative error `ε`. -/
def HamApprox (n : ℕ) (ε : ℝ) : (Fin n → Bool) → (Fin n → Bool) → ℝ → Prop :=
  RelApprox (fun x y ↦ (hammingDist x y : ℝ)) ε

/-- Characterization of `HamApprox`. -/
theorem hamApprox_iff {n : ℕ} {ε : ℝ} {x y : Fin n → Bool} {est : ℝ} :
    HamApprox n ε x y est ↔
      (1 - ε) * (hammingDist x y : ℝ) ≤ est ∧ est ≤ (1 + ε) * (hammingDist x y : ℝ) := by rfl

/-- `DIS_ε[G]` (Section 3): approximating shortest-path vertex distances in a graph `G` up to
relative error `ε`. -/
def GraphDistApprox {V : Type*} (G : SimpleGraph V) (ε : ℝ) : V → V → ℝ → Prop :=
  RelApprox (fun u v ↦ (G.dist u v : ℝ)) ε

/-- Characterization of `GraphDistApprox`. -/
theorem graphDistApprox_iff {V : Type*} {G : SimpleGraph V} {ε : ℝ} {u v : V} {est : ℝ} :
    GraphDistApprox G ε u v est ↔
      (1 - ε) * (G.dist u v : ℝ) ≤ est ∧ est ≤ (1 + ε) * (G.dist u v : ℝ) := by rfl

/-- `MOD_ε` (Section 3.1): approximating `|x - y|` for `m`-bit unsigned integers `x, y` up to
relative error `ε`. -/
def ModApprox (m : ℕ) (ε : ℝ) : Fin (2 ^ m) → Fin (2 ^ m) → ℝ → Prop :=
  RelApprox (fun x y ↦ |(x.val : ℝ) - (y.val : ℝ)|) ε

/-- Characterization of `ModApprox`. -/
theorem modApprox_iff {m : ℕ} {ε : ℝ} {x y : Fin (2 ^ m)} {est : ℝ} :
    ModApprox m ε x y est ↔
      (1 - ε) * |(x.val : ℝ) - (y.val : ℝ)| ≤ est ∧
      est ≤ (1 + ε) * |(x.val : ℝ) - (y.val : ℝ)| := by rfl

/-- `GT` (Section 3.1): the Greater-Than Boolean function on `m`-bit integers (`true` iff
`x ≥ y`, `false` iff `x < y`). -/
def GreaterThanRel (m : ℕ) (x y : Fin (2 ^ m)) (b : Bool) : Prop :=
  b = decide (y.val ≤ x.val)

/-- Characterization of `GreaterThanRel`. -/
theorem greaterThanRel_iff {m : ℕ} {x y : Fin (2 ^ m)} {b : Bool} :
    GreaterThanRel m x y b ↔ b = decide (y.val ≤ x.val) := by rfl

/-- Decoding a `k`-bit string (`k ≥ 1`) into a signed binary fraction in `[-1, 1]` as in
Section 4: bit `0` specifies the sign (`false` for `+`, `true` for `-`), and bits
`1, ..., k - 1` specify `∑_{j=1}^{k-1} z_j 2^{-j}`. -/
noncomputable def decodeSignedFrac (k : ℕ) (b : Fin k → Bool) : ℝ :=
  if hk : 0 < k then
    let mag : ℝ := ∑ j : Fin (k - 1),
      (if b ⟨j.val + 1, by omega⟩ then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ))
    if b ⟨0, hk⟩ then -mag else mag
  else 0

/-- Formula for `decodeSignedFrac` when `0 < k`. -/
theorem decodeSignedFrac_of_pos {k : ℕ} (hk : 0 < k) (b : Fin k → Bool) :
    decodeSignedFrac k b =
      let mag : ℝ := ∑ j : Fin (k - 1),
        (if b ⟨j.val + 1, by omega⟩ then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ))
      if b ⟨0, hk⟩ then -mag else mag := by
  unfold decodeSignedFrac
  simp only [hk, dite_true]

/-- `decodeSignedFrac 0 b = 0`. -/
theorem decodeSignedFrac_zero (b : Fin 0 → Bool) : decodeSignedFrac 0 b = 0 := by
  unfold decodeSignedFrac
  simp

/-- The `ℓ₁` distance between two vectors in `[-1, 1]^n` whose entries are `k`-bit signed
binary fractions. -/
noncomputable def l1VecDist (n k : ℕ) (x y : Fin n → Fin k → Bool) : ℝ :=
  ∑ i : Fin n, |decodeSignedFrac k (x i) - decodeSignedFrac k (y i)|

/-- Formula for `l1VecDist`. -/
theorem l1VecDist_eq (n k : ℕ) (x y : Fin n → Fin k → Bool) :
    l1VecDist n k x y = ∑ i : Fin n, |decodeSignedFrac k (x i) - decodeSignedFrac k (y i)| := by
  rfl

/-- Relative-error `ℓ₁` distance problem for `n`-dimensional vectors with `k`-bit entries
(Theorem 4 / Section 4). -/
def L1VecApprox (n k : ℕ) (ε : ℝ) :
    (Fin n → Fin k → Bool) → (Fin n → Fin k → Bool) → ℝ → Prop :=
  RelApprox (l1VecDist n k) ε

/-- Characterization of `L1VecApprox`. -/
theorem l1VecApprox_iff {n k : ℕ} {ε : ℝ} {x y : Fin n → Fin k → Bool} {est : ℝ} :
    L1VecApprox n k ε x y est ↔
      (1 - ε) * l1VecDist n k x y ≤ est ∧ est ≤ (1 + ε) * l1VecDist n k x y := by rfl

/-! ### Graph-theoretic definitions (Section 3 & Appendix) -/

/-- A scale-`k` embedding `G ↪_k H` between graphs (Definition, Section 3): `k ≥ 1` and there
exists `σ : V → W` such that `d_H(σ a, σ b) = k * d_G(a, b)` for all `a, b ∈ V`. -/
def ScaleEmbedding {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) : Prop :=
  0 < k ∧ ∃ σ : V → W, ∀ a b : V, H.dist (σ a) (σ b) = k * G.dist a b

/-- Characterization of `ScaleEmbedding`. -/
theorem scaleEmbedding_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} :
    ScaleEmbedding G H k ↔
      0 < k ∧ ∃ σ : V → W, ∀ a b : V, H.dist (σ a) (σ b) = k * G.dist a b := by rfl

/-- A graph `G` is a partial cube if it admits a scale-1 (isometric) embedding into some
hypercube graph `Q_m` (Section 3). -/
def IsPartialCube {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, ScaleEmbedding G (SimpleGraph.hypercubeGraph m) 1

/-- Characterization of `IsPartialCube`. -/
theorem isPartialCube_iff {V : Type*} {G : SimpleGraph V} :
    IsPartialCube G ↔ ∃ m : ℕ, ScaleEmbedding G (SimpleGraph.hypercubeGraph m) 1 := by rfl

/-- A graph `G` is an `ℓ₁`-graph if its path metric `d_G` admits an isometric embedding into
`(ℝ^m, ‖·‖₁)` for some `m : ℕ` (Definition, Section 3). -/
def IsL1Graph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (f : V → Fin m → ℝ), ∀ u v : V, (G.dist u v : ℝ) = ∑ i : Fin m, |f u i - f v i|

/-- Characterization of `IsL1Graph`. -/
theorem isL1Graph_iff {V : Type*} {G : SimpleGraph V} :
    IsL1Graph G ↔
      ∃ (m : ℕ) (f : V → Fin m → ℝ),
        ∀ u v : V, (G.dist u v : ℝ) = ∑ i : Fin m, |f u i - f v i| := by rfl

/-- A set of vertices `S ⊆ V` is convex in `G` if every vertex lying on a shortest path between
two vertices of `S` also belongs to `S` (Section 3). -/
def IsGraphConvex {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y z : V⦄, x ∈ S → y ∈ S → G.dist x y = G.dist x z + G.dist z y → z ∈ S

/-- Characterization of `IsGraphConvex`. -/
theorem isGraphConvex_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsGraphConvex G S ↔
      ∀ ⦃x y z : V⦄, x ∈ S → y ∈ S → G.dist x y = G.dist x z + G.dist z y → z ∈ S := by rfl

/-- The half-space `G(a | b) := {x ∈ V | d_G(x, a) < d_G(x, b)}` of vertices strictly closer
to `a` than to `b` (Section 3 & Appendix). -/
def closerSet {V : Type*} (G : SimpleGraph V) (a b : V) : Set V :=
  {x : V | G.dist x a < G.dist x b}

/-- Membership characterization for `closerSet`. -/
@[simp]
theorem mem_closerSet {V : Type*} {G : SimpleGraph V} {a b x : V} :
    x ∈ closerSet G a b ↔ G.dist x a < G.dist x b := Iff.rfl

end Papers.arxiv_1810_12808
