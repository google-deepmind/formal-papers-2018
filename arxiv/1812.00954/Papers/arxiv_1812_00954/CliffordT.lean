module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Vadym Kliuchnikov, Luke
   Schaeffer, "Trading T gates for dirty qubits in state preparation and unitary synthesis",
   arXiv:1812.00954, https://arxiv.org/abs/1812.00954, DOI:
   https://doi.org/10.22331/q-2024-06-17-1375. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Layered Clifford+T Quantum Circuits

This module establishes the layered Clifford+T quantum circuit model for the formalization of
Low, Kliuchnikov, and Schaeffer, *"Trading T gates for dirty qubits in state preparation and
unitary synthesis"* (`arXiv:1812.00954`), built directly on `Cslib.Quantum.Qubits`,
`Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, and `Cslib.Quantum.Circuit`.

## Main definitions

* `Papers.arxiv_1812_00954.gateS`, `gateSInv`, `gateTInv`: single-qubit phase gates `S`,
  `S†`, and `T†` complementing `Cslib.Quantum.Gate.{hadamard, not, pauliZ, phaseT, cnot}`.
* `Papers.arxiv_1812_00954.CliffordTGate`: elementary Clifford+T gate placed on `Fin n` wires,
  compiling to `Cslib.Quantum.PlacedGate n`.
* `Papers.arxiv_1812_00954.LayeredCircuit`: wire-disjoint layered Clifford+T circuit compiling
  to `Cslib.Quantum.Circuit n`, with `depth`, `tCount`, `tDepth`, `cliffordDepth`, `cnotCount`,
  sequential composition (`append`), adjoint (`dagger`), wire embedding (`mapWires`), and
  parallel composition on disjoint wires (`parallel`).

## Main results

* `LayeredCircuit.matrix_parallel`: parallel composition of wire-disjoint circuits realizes
  the product of their commuting unitaries with depth `max d₁ d₂` and additive T-count.
* `LayeredCircuit.matrix_dagger`: circuit adjoint computes the inverse unitary preserving all
  depth and T-count metrics.
* `LayeredCircuit.eval_mapWires_ket_of_classical`: wire-embedded classical circuits preserve all
  untouched wires and act via `Cslib.Quantum.glue`.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real
open scoped Matrix.Norms.L2Operator

/-! ### Elementary single-qubit and two-qubit gates -/

private def fin1BoolEquiv : (Fin 1 → Bool) ≃ Bool :=
  Equiv.funUnique (Fin 1) Bool

private theorem fin1_eq_const (w : Fin 1 → Bool) : w = fun _ ↦ w 0 :=
  funext fun i ↦ by rw [Fin.eq_zero i]

private theorem diag1_mem_unitaryGroup (z : ℂ) (hz : z * star z = 1) :
    Matrix.of (fun y x : Fin 1 → Bool ↦
      if y 0 = x 0 then (if x 0 then z else 1) else 0) ∈
      Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, Matrix.of_apply]
  have hsum : (∑ w : Fin 1 → Bool,
      (if y 0 = w 0 then (if w 0 then z else 1) else 0) *
        star (if x 0 = w 0 then (if w 0 then z else 1) else 0)) =
      ∑ b : Bool, (if y 0 = b then (if b then z else 1) else 0) *
        star (if x 0 = b then (if b then z else 1) else 0) :=
    Fintype.sum_equiv fin1BoolEquiv _ _ fun _ ↦ rfl
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [hsum, Fintype.sum_bool, if_congr heq rfl rfl]
  cases y 0 <;> cases x 0 <;> first | (simp; done) | simpa using hz

/-- Single-qubit phase gate `S = diag(1, i)`. -/
noncomputable def gateS : Gate 1 :=
  ⟨Matrix.of fun y x ↦ if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0,
    diag1_mem_unitaryGroup Complex.I (by simp)⟩

/-- Single-qubit inverse phase gate `S† = diag(1, -i)`. -/
noncomputable def gateSInv : Gate 1 :=
  ⟨Matrix.of fun y x ↦ if y 0 = x 0 then (if x 0 then -Complex.I else 1) else 0,
    diag1_mem_unitaryGroup (-Complex.I) (by simp)⟩

/-- Single-qubit inverse `T` gate `T† = diag(1, e^{-iπ/4})`. -/
noncomputable def gateTInv : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (if x 0 then Complex.exp (-(Complex.I * (π / 4))) else 1) else 0,
    diag1_mem_unitaryGroup (Complex.exp (-(Complex.I * (π / 4)))) (by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h0 : -(Complex.I * ((π : ℂ) / 4)) +
          (starRingEnd ℂ) (-(Complex.I * ((π : ℂ) / 4))) = 0 := by
        simp only [map_neg, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
        ring
      rw [h0, Complex.exp_zero])⟩

@[simp]
theorem gateS_apply (y x : Fin 1 → Bool) :
    (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by rfl

@[simp]
theorem gateSInv_apply (y x : Fin 1 → Bool) :
    (gateSInv : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then -Complex.I else 1) else 0 := by rfl

@[simp]
theorem gateTInv_apply (y x : Fin 1 → Bool) :
    (gateTInv : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (-(Complex.I * (π / 4))) else 1) else 0 := by rfl

theorem gate1_mul_apply (U V : Gate 1) (y x : Fin 1 → Bool) :
    ((U * V : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ ↦ true) *
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) x +
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ ↦ false) *
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) x := by
  change ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y x = _
  rw [Matrix.mul_apply]
  have hsum : (∑ w : Fin 1 → Bool,
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y w *
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) w x) =
      ∑ b : Bool,
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ ↦ b) *
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) x := by
    refine Fintype.sum_equiv fin1BoolEquiv _ _ fun w ↦ ?_
    have hw : (fun _ : Fin 1 ↦ fin1BoolEquiv w) = w := (fin1_eq_const w).symm
    rw [hw]
  rw [hsum, Fintype.sum_bool]

private theorem gate1_mul_eq_one (U V : Gate 1)
    (h : ∀ y x : Fin 1 → Bool,
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ ↦ true) *
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) x +
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ ↦ false) *
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) x =
      if y 0 = x 0 then 1 else 0) : U * V = 1 := by
  apply Subtype.ext; ext y x
  rw [gate1_mul_apply, Submonoid.coe_one, Matrix.one_apply]
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [if_congr heq rfl rfl]; exact h y x

theorem gateS_mul_gateSInv : gateS * gateSInv = 1 :=
  gate1_mul_eq_one _ _ fun y x ↦ by cases hy : y 0 <;> cases hx : x 0 <;> simp [hy, hx]

theorem gateSInv_eq_inv : gateSInv = gateS⁻¹ :=
  (inv_eq_of_mul_eq_one_right gateS_mul_gateSInv).symm

theorem gateS_mul_self : gateS * gateS = Gate.pauliZ := by
  apply Subtype.ext; ext y x; rw [gate1_mul_apply]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [hy, hx]

theorem gateSInv_eq_cube : gateSInv = gateS * gateS * gateS := by
  apply Subtype.ext; ext y x; rw [gate1_mul_apply, gateS_mul_self]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [hy, hx]

theorem gateT_mul_gateTInv : Gate.phaseT * gateTInv = 1 :=
  gate1_mul_eq_one _ _ fun y x ↦ by
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hy, hx, ← Complex.exp_add]

theorem gateTInv_eq_inv : gateTInv = Gate.phaseT⁻¹ :=
  (inv_eq_of_mul_eq_one_right gateT_mul_gateTInv).symm

theorem gateT_mul_self : Gate.phaseT * Gate.phaseT = gateS := by
  apply Subtype.ext; ext y x; rw [gate1_mul_apply]
  have hpi : Complex.exp (Complex.I * ((π : ℂ) / 4)) * Complex.exp (Complex.I * ((π : ℂ) / 4)) =
      Complex.I := by
    rw [← Complex.exp_add, show Complex.I * ((π : ℂ) / 4) + Complex.I * ((π : ℂ) / 4) =
      ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [hy, hx, hpi]

theorem gateTInv_eq_gateSInv_mul_gateT : gateTInv = gateSInv * Gate.phaseT := by
  calc gateTInv = gateSInv * (gateS * gateTInv) := by
        rw [← mul_assoc, mul_eq_one_iff_eq_inv.mpr gateSInv_eq_inv, one_mul]
    _ = gateSInv * (Gate.phaseT * Gate.phaseT * gateTInv) := by rw [gateT_mul_self]
    _ = gateSInv * Gate.phaseT := by rw [mul_assoc Gate.phaseT, gateT_mul_gateTInv, mul_one]

theorem gatePauliZ_mul_self : Gate.pauliZ * Gate.pauliZ = 1 :=
  gate1_mul_eq_one _ _ fun y x ↦ by cases hy : y 0 <;> cases hx : x 0 <;> simp [hy, hx]

theorem gateNot_eq_hadamard_pauliZ_hadamard :
    Gate.not = Gate.hadamard * Gate.pauliZ * Gate.hadamard := by
  apply Subtype.ext; ext y x
  rw [gate1_mul_apply, gate1_mul_apply, gate1_mul_apply, Gate.not_apply]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) +
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 := by
    have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [h2]; norm_num
  have heq : (y = fun _ ↦ !x 0) ↔ y 0 = !x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [if_congr heq rfl rfl]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [hy, hx, Gate.hadamard_apply, hsq]

theorem gateNot_mul_self : Gate.not * Gate.not = 1 := by
  rw [gateNot_eq_hadamard_pauliZ_hadamard]
  calc Gate.hadamard * Gate.pauliZ * Gate.hadamard *
        (Gate.hadamard * Gate.pauliZ * Gate.hadamard)
      = Gate.hadamard * Gate.pauliZ * (Gate.hadamard * Gate.hadamard) *
          Gate.pauliZ * Gate.hadamard := by group
    _ = Gate.hadamard * (Gate.pauliZ * Gate.pauliZ) * Gate.hadamard := by
        rw [Gate.hadamard_mul_self]; group
    _ = 1 := by rw [gatePauliZ_mul_self, mul_one, Gate.hadamard_mul_self]

theorem gateCNOT_mul_self : Gate.cnot * Gate.cnot = 1 := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply]
  simp only [Gate.cnot_apply]
  rw [Finset.sum_eq_single (Function.update x 1 (x 1 ^^ x 0))]
  · have hinv : Function.update (Function.update x 1 (x 1 ^^ x 0)) 1
        ((Function.update x 1 (x 1 ^^ x 0)) 1 ^^ (Function.update x 1 (x 1 ^^ x 0)) 0) = x := by
      funext i; fin_cases i <;> simp [Function.update]
    rw [hinv]; simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The canonical Clifford+T gate set `{H, X, Z, S, S†, T, T†, CNOT}`. -/
noncomputable def cliffordTSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, Gate.not⟩, ⟨1, Gate.pauliZ⟩, ⟨1, gateS⟩, ⟨1, gateSInv⟩,
    ⟨1, Gate.phaseT⟩, ⟨1, gateTInv⟩, ⟨2, Gate.cnot⟩}

/-- Wire embedding for a single qubit. -/
def emb1 {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ q, fun i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]⟩

/-- Wire embedding for two distinct qubits `(a, b)`. -/
def emb2 {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then a else b, fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab
    · exact absurd hij hab.symm
    · rfl⟩

/-- Wire embedding for three pairwise distinct qubits `(a, b, c)`. -/
def emb3 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then a else if i = 1 then b else c, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem emb1_apply {n : ℕ} (q : Fin n) (i : Fin 1) : emb1 q i = q := by rfl
@[simp] theorem emb2_zero {n : ℕ} (a b : Fin n) (hab : a ≠ b) : emb2 a b hab 0 = a := by rfl
@[simp] theorem emb2_one {n : ℕ} (a b : Fin n) (hab : a ≠ b) : emb2 a b hab 1 = b := by rfl
@[simp] theorem emb3_zero {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    emb3 a b c hab hac hbc 0 = a := by rfl
@[simp] theorem emb3_one {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    emb3 a b c hab hac hbc 1 = b := by rfl
@[simp] theorem emb3_two {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    emb3 a b c hab hac hbc 2 = c := by rfl

/-! ### Placed Clifford+T gates -/

/-- An elementary Clifford+T gate placed on wires of an `n`-qubit register. -/
inductive CliffordTGate (n : ℕ) where
  /-- Hadamard gate `H` on qubit `q`. -/
  | h (q : Fin n)
  /-- Pauli-`X` (NOT) gate on qubit `q`. -/
  | x (q : Fin n)
  /-- Pauli-`Z` gate on qubit `q`. -/
  | z (q : Fin n)
  /-- Phase gate `S = diag(1, i)` on qubit `q`. -/
  | s (q : Fin n)
  /-- Inverse phase gate `S† = diag(1, -i)` on qubit `q`. -/
  | sdg (q : Fin n)
  /-- Non-Clifford `T = diag(1, e^{iπ/4})` gate on qubit `q`. -/
  | t (q : Fin n)
  /-- Inverse non-Clifford `T† = diag(1, e^{-iπ/4})` gate on qubit `q`. -/
  | tdg (q : Fin n)
  /-- Controlled-NOT gate `CNOT(c, tgt)` on distinct qubits `c ≠ tgt`. -/
  | cnot (c tgt : Fin n) (hct : c ≠ tgt)
  deriving DecidableEq

namespace CliffordTGate

variable {n m : ℕ}

/-- The finite set of qubits acted on by a `CliffordTGate`. -/
@[expose] def wireSet : CliffordTGate n → Finset (Fin n)
  | h q | x q | z q | s q | sdg q | t q | tdg q => {q}
  | cnot c tgt _ => {c, tgt}

/-- Whether the gate is a non-Clifford `T` or `T†` gate. -/
@[expose] def isT : CliffordTGate n → Bool
  | t _ | tdg _ => true
  | _ => false

/-- Whether the gate is a two-qubit gate (`CNOT`). -/
@[expose] def isTwoQubit : CliffordTGate n → Bool
  | cnot _ _ _ => true
  | _ => false

/-- Whether the gate counts toward Clifford depth (`main.tex:443`: two-qubit Clifford or T gate). -/
@[expose] def isCliffordDepthGate (g : CliffordTGate n) : Bool :=
  g.isTwoQubit || g.isT

/-- The adjoint (inverse) elementary gate. -/
def adjoint : CliffordTGate n → CliffordTGate n
  | h q => h q
  | x q => x q
  | z q => z q
  | s q => sdg q
  | sdg q => s q
  | t q => tdg q
  | tdg q => t q
  | cnot c tgt hct => cnot c tgt hct

/-- Reindexing wires along an embedding `e : Fin m ↪ Fin n`. -/
@[expose] def mapWires (e : Fin m ↪ Fin n) : CliffordTGate m → CliffordTGate n
  | h q => h (e q)
  | x q => x (e q)
  | z q => z (e q)
  | s q => s (e q)
  | sdg q => sdg (e q)
  | t q => t (e q)
  | tdg q => tdg (e q)
  | cnot c tgt hct => cnot (e c) (e tgt) (fun heq ↦ hct (e.injective heq))

/-- Compilation to `Cslib.Quantum.PlacedGate n`. -/
noncomputable def toPlacedGate : CliffordTGate n → PlacedGate n
  | h q => ⟨1, Gate.hadamard, emb1 q⟩
  | x q => ⟨1, Gate.not, emb1 q⟩
  | z q => ⟨1, Gate.pauliZ, emb1 q⟩
  | s q => ⟨1, gateS, emb1 q⟩
  | sdg q => ⟨1, gateSInv, emb1 q⟩
  | t q => ⟨1, Gate.phaseT, emb1 q⟩
  | tdg q => ⟨1, gateTInv, emb1 q⟩
  | cnot c tgt hct => ⟨2, Gate.cnot, emb2 c tgt hct⟩

@[simp] theorem wireSet_h (q : Fin n) : (h q).wireSet = {q} := rfl
@[simp] theorem wireSet_x (q : Fin n) : (x q).wireSet = {q} := rfl
@[simp] theorem wireSet_z (q : Fin n) : (z q).wireSet = {q} := rfl
@[simp] theorem wireSet_s (q : Fin n) : (s q).wireSet = {q} := rfl
@[simp] theorem wireSet_sdg (q : Fin n) : (sdg q).wireSet = {q} := rfl
@[simp] theorem wireSet_t (q : Fin n) : (t q).wireSet = {q} := rfl
@[simp] theorem wireSet_tdg (q : Fin n) : (tdg q).wireSet = {q} := rfl
@[simp] theorem wireSet_cnot (c tgt : Fin n) (hct) : (cnot c tgt hct).wireSet = {c, tgt} := rfl
@[simp] theorem isT_h (q : Fin n) : (h q).isT = false := rfl
@[simp] theorem isT_x (q : Fin n) : (x q).isT = false := rfl
@[simp] theorem isT_z (q : Fin n) : (z q).isT = false := rfl
@[simp] theorem isT_s (q : Fin n) : (s q).isT = false := rfl
@[simp] theorem isT_sdg (q : Fin n) : (sdg q).isT = false := rfl
@[simp] theorem isT_t (q : Fin n) : (t q).isT = true := rfl
@[simp] theorem isT_tdg (q : Fin n) : (tdg q).isT = true := rfl
@[simp] theorem isT_cnot (c tgt : Fin n) (hct) : (cnot c tgt hct).isT = false := rfl
@[simp] theorem mapWires_h (e : Fin m ↪ Fin n) (q : Fin m) : (h q).mapWires e = h (e q) := rfl
@[simp] theorem mapWires_x (e : Fin m ↪ Fin n) (q : Fin m) : (x q).mapWires e = x (e q) := rfl
@[simp] theorem mapWires_z (e : Fin m ↪ Fin n) (q : Fin m) : (z q).mapWires e = z (e q) := rfl
@[simp] theorem mapWires_s (e : Fin m ↪ Fin n) (q : Fin m) : (s q).mapWires e = s (e q) := rfl
@[simp] theorem mapWires_sdg (e : Fin m ↪ Fin n) (q : Fin m) :
    (sdg q).mapWires e = sdg (e q) := rfl
@[simp] theorem mapWires_t (e : Fin m ↪ Fin n) (q : Fin m) : (t q).mapWires e = t (e q) := rfl
@[simp] theorem mapWires_tdg (e : Fin m ↪ Fin n) (q : Fin m) :
    (tdg q).mapWires e = tdg (e q) := rfl
@[simp] theorem mapWires_cnot (e : Fin m ↪ Fin n) (c tgt : Fin m) (hct) :
    (cnot c tgt hct).mapWires e = cnot (e c) (e tgt) (fun heq ↦ hct (e.injective heq)) := rfl
@[simp] theorem wireSet_adjoint (g : CliffordTGate n) : g.adjoint.wireSet = g.wireSet := by
  cases g <;> rfl
@[simp] theorem isT_adjoint (g : CliffordTGate n) : g.adjoint.isT = g.isT := by cases g <;> rfl
@[simp] theorem isTwoQubit_adjoint (g : CliffordTGate n) : g.adjoint.isTwoQubit = g.isTwoQubit := by
  cases g <;> rfl
@[simp] theorem isCliffordDepthGate_adjoint (g : CliffordTGate n) :
    g.adjoint.isCliffordDepthGate = g.isCliffordDepthGate := by cases g <;> rfl
@[simp] theorem isT_mapWires (e : Fin m ↪ Fin n) (g : CliffordTGate m) :
    (g.mapWires e).isT = g.isT := by cases g <;> rfl
@[simp] theorem isTwoQubit_mapWires (e : Fin m ↪ Fin n) (g : CliffordTGate m) :
    (g.mapWires e).isTwoQubit = g.isTwoQubit := by cases g <;> rfl
@[simp] theorem isCliffordDepthGate_mapWires (e : Fin m ↪ Fin n) (g : CliffordTGate m) :
    (g.mapWires e).isCliffordDepthGate = g.isCliffordDepthGate := by cases g <;> rfl
@[simp] theorem wireSet_mapWires (e : Fin m ↪ Fin n) (g : CliffordTGate m) :
    (g.mapWires e).wireSet = g.wireSet.map e := by cases g <;> simp [mapWires, wireSet]

theorem toPlacedGate_mem_cliffordTSet (g : CliffordTGate n) :
    (⟨g.toPlacedGate.arity, g.toPlacedGate.gate⟩ : Σ k, Gate k) ∈ cliffordTSet := by
  cases g <;> simp [toPlacedGate, cliffordTSet]

theorem mem_wireSet_iff_exists_wire (g : CliffordTGate n) (j : Fin n) :
    j ∈ g.wireSet ↔ ∃ i, g.toPlacedGate.wires i = j := by
  cases g with
  | cnot c tgt hct =>
    simp only [wireSet, toPlacedGate, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  | _ =>
    simp only [wireSet, toPlacedGate, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, rfl⟩
    · rintro ⟨i, rfl⟩; exact emb1_apply _ i

theorem toPlacedGate_mapWires (e : Fin m ↪ Fin n) (g : CliffordTGate m) :
    (g.mapWires e).toPlacedGate = g.toPlacedGate.mapWires e := by
  cases g with
  | cnot c tgt hct =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires]
    congr 1; ext i; fin_cases i <;> rfl
  | _ =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires]
    congr 1

theorem matrix_adjoint (g : CliffordTGate n) :
    g.adjoint.toPlacedGate.matrix = (g.toPlacedGate.matrix)⁻¹ := by
  symm; apply inv_eq_of_mul_eq_one_right
  have hp : ∀ {k} (e : Fin k ↪ Fin n) (U V : Gate k), U * V = 1 → place e U * place e V = 1 :=
    fun e U V h ↦ by rw [← map_mul, h, map_one]
  cases g with
  | h q => exact hp (emb1 q) _ _ Gate.hadamard_mul_self
  | x q => exact hp (emb1 q) _ _ gateNot_mul_self
  | z q => exact hp (emb1 q) _ _ gatePauliZ_mul_self
  | s q => exact hp (emb1 q) _ _ gateS_mul_gateSInv
  | sdg q => exact hp (emb1 q) gateSInv gateS (by rw [gateSInv_eq_inv, inv_mul_cancel])
  | t q => exact hp (emb1 q) _ _ gateT_mul_gateTInv
  | tdg q => exact hp (emb1 q) gateTInv Gate.phaseT (by rw [gateTInv_eq_inv, inv_mul_cancel])
  | cnot c t h => exact hp (emb2 c t h) _ _ gateCNOT_mul_self

/-! #### Action of elementary placed gates on computational basis states `ket x` -/

theorem eval_x_ket (q : Fin n) (x : Fin n → Bool) :
    (CliffordTGate.x q).toPlacedGate.eval (ket x) = ket (Function.update x q (!x q)) := by
  ext y
  change ((PlacedGate.mk 1 Gate.not (emb1 q)).eval (ket x)).ofLp y = _
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply, Gate.not_apply]
  have hiff : ((∀ j, (¬∃ i, emb1 q i = j) → y j = x j) ∧
      y ∘ emb1 q = fun _ ↦ !(x ∘ emb1 q) 0) ↔ y = Function.update x q (!x q) := by
    constructor
    · rintro ⟨h1, h2⟩; funext j
      by_cases hj : j = q
      · subst hj
        have h0 := congrFun h2 0
        simpa [Function.update] using h0
      · rw [Function.update_of_ne hj]
        exact h1 j (by rintro ⟨i, hi⟩; exact hj (by rw [emb1_apply] at hi; exact hi.symm))
    · rintro rfl
      refine ⟨fun j hj ↦ Function.update_of_ne (fun heq ↦ hj ⟨0, heq.symm⟩) _ _, ?_⟩
      funext i; simp [Function.update]
  split_ifs with h1 h2 h3 h3 h3
  · rfl
  · exact absurd (hiff.mp ⟨h1, h2⟩) h3
  · exact absurd (hiff.mpr h3).2 h2
  · rfl
  · exact absurd (hiff.mpr h3).1 h1
  · rfl

theorem eval_cnot_ket (c tgt : Fin n) (hct : c ≠ tgt) (x : Fin n → Bool) :
    (CliffordTGate.cnot c tgt hct).toPlacedGate.eval (ket x) =
      ket (Function.update x tgt (x tgt ^^ x c)) := by
  ext y
  change ((PlacedGate.mk 2 Gate.cnot (emb2 c tgt hct)).eval (ket x)).ofLp y = _
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply, Gate.cnot_apply]
  have hiff : ((∀ j, (¬∃ i, emb2 c tgt hct i = j) → y j = x j) ∧
      y ∘ emb2 c tgt hct = Function.update (x ∘ emb2 c tgt hct) 1 ((x ∘ emb2 c tgt hct) 1 ^^
        (x ∘ emb2 c tgt hct) 0)) ↔ y = Function.update x tgt (x tgt ^^ x c) := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjt : j = tgt
      · subst hjt
        have h1 := congrFun hon 1
        simp only [Function.comp_apply, Function.update_self, emb2_zero, emb2_one] at h1
        simpa [Function.update] using h1
      · by_cases hjc : j = c
        · subst hjc
          have h0 := congrFun hon 0
          simp only [Function.comp_apply, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
            emb2_zero] at h0
          rw [Function.update_of_ne hct]; exact h0
        · rw [Function.update_of_ne hjt]
          refine hoff j ?_
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hjc (by simpa [emb2_zero] using hi.symm)
          · exact hjt (by simpa [emb2_one] using hi.symm)
    · rintro rfl
      refine ⟨fun j hj ↦ Function.update_of_ne (fun heq ↦ hj ⟨1, heq.symm⟩) _ _, ?_⟩
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Function.comp_apply, emb2_zero,
          Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Function.update_of_ne hct]
      · simp only [Fin.mk_one, Function.comp_apply, emb2_one, emb2_zero, Function.update_self]
  split_ifs with h1 h2 h3 h3 h3
  · rfl
  · exact absurd (hiff.mp ⟨h1, h2⟩) h3
  · exact absurd (hiff.mpr h3).2 h2
  · rfl
  · exact absurd (hiff.mpr h3).1 h1
  · rfl

private theorem eval_diag1_ket (q : Fin n) (U : Gate 1) (val : ℂ)
    (hU : ∀ y x : Fin 1 → Bool,
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
        if y 0 = x 0 then (if x 0 then val else 1) else 0)
    (x : Fin n → Bool) :
    (PlacedGate.mk 1 U (emb1 q)).eval (ket x) = (if x q then val else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul, hU]
  simp only [Function.comp_apply, emb1_apply]
  have hiff : ((∀ j, (¬∃ _ : Fin 1, q = j) → y j = x j) ∧ y q = x q) ↔ y = x := by
    constructor
    · rintro ⟨h1, h2⟩; funext j
      by_cases hj : j = q
      · exact hj ▸ h2
      · exact h1 j (by rintro ⟨_, hi⟩; exact hj hi.symm)
    · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
  by_cases h : y = x
  · subst h; simp
  · simp only [h, ↓reduceIte, mul_zero]
    by_cases h1 : ∀ (j : Fin n), (¬∃ _ : Fin 1, q = j) → y j = x j
    · by_cases h2 : y q = x q
      · exact absurd (hiff.mp ⟨h1, h2⟩) h
      · rw [ite_eq_left_iff.mpr (fun ha ↦ absurd h1 ha),
            ite_eq_right_iff.mpr (fun ha ↦ absurd ha h2)]
    · rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha h1)]

theorem eval_z_ket (q : Fin n) (x : Fin n → Bool) :
    (CliffordTGate.z q).toPlacedGate.eval (ket x) = (if x q then (-1 : ℂ) else 1) • ket x :=
  eval_diag1_ket q Gate.pauliZ (-1) (fun y x ↦ by
    rw [Gate.pauliZ_apply]; by_cases h : y 0 = x 0 <;> simp [h]) x

theorem eval_s_ket (q : Fin n) (x : Fin n → Bool) :
    (CliffordTGate.s q).toPlacedGate.eval (ket x) = (if x q then Complex.I else 1) • ket x :=
  eval_diag1_ket q gateS Complex.I gateS_apply x

theorem eval_sdg_ket (q : Fin n) (x : Fin n → Bool) :
    (CliffordTGate.sdg q).toPlacedGate.eval (ket x) = (if x q then -Complex.I else 1) • ket x :=
  eval_diag1_ket q gateSInv (-Complex.I) gateSInv_apply x

theorem eval_t_ket (q : Fin n) (x : Fin n → Bool) :
    (CliffordTGate.t q).toPlacedGate.eval (ket x) =
      (if x q then Complex.exp (Complex.I * (π / 4)) else 1) • ket x :=
  eval_diag1_ket q Gate.phaseT (Complex.exp (Complex.I * (π / 4))) Gate.phaseT_apply x

theorem eval_tdg_ket (q : Fin n) (x : Fin n → Bool) :
    (CliffordTGate.tdg q).toPlacedGate.eval (ket x) =
      (if x q then Complex.exp (-(Complex.I * (π / 4))) else 1) • ket x :=
  eval_diag1_ket q gateTInv (Complex.exp (-(Complex.I * (π / 4)))) gateTInv_apply x

theorem eval_h_ket (q : Fin n) (x : Fin n → Bool) :
    (CliffordTGate.h q).toPlacedGate.eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (Function.update x q false) +
        (if x q then (-1 : ℂ) else 1) • ket (Function.update x q true)) := by
  ext y
  change ((PlacedGate.mk 1 Gate.hadamard (emb1 q)).eval (ket x)).ofLp y = _
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [Gate.hadamard_apply, Function.comp_apply, emb1_apply,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply, smul_eq_mul]
  by_cases hoff : ∀ (j : Fin n), (¬∃ _ : Fin 1, q = j) → y j = x j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hoff h)]
    have hupdate : ∀ b : Bool, (y = Function.update x q b) ↔ y q = b := fun b ↦ by
      constructor
      · rintro rfl; simp
      · intro hyq; funext j
        by_cases hj : j = q
        · subst hj; simpa using hyq
        · rw [Function.update_of_ne hj]
          exact hoff j (by rintro ⟨_, hi⟩; exact hj hi.symm)
    rw [if_congr (hupdate false) rfl rfl, if_congr (hupdate true) rfl rfl]
    cases y q <;> cases x q <;> simp [mul_comm]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hoff)]
    have hne : ∀ b : Bool, y ≠ Function.update x q b := fun b heq ↦ hoff fun j hj ↦ by
      have hjq : j ≠ q := fun h ↦ hj ⟨0, h.symm⟩
      rw [heq, Function.update_of_ne hjq]
    simp [hne false, hne true]

end CliffordTGate

/-! ### Commutation of gates on disjoint wires -/

/-- Two placed gates on disjoint wire sets commute as unitary matrices. -/
theorem placedGate_commute_of_disjoint {n : ℕ} (g₁ g₂ : PlacedGate n)
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  change (g₁.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (g₂.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
    (g₂.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (g₁.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hoff : ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j
  · let z₁ : Fin n → Bool := fun j ↦ if ∃ i, g₁.wires i = j then x j else y j
    let z₂ : Fin n → Bool := fun j ↦ if ∃ i, g₂.wires i = j then x j else y j
    have hz₁_off1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z₁ j := by
      intro j hj; simp [z₁, hj]
    have hz₁_off2 : ∀ j, (¬∃ i, g₂.wires i = j) → z₁ j = x j := by
      intro j hj
      by_cases h1 : ∃ i, g₁.wires i = j
      · simp [z₁, h1]
      · simp [z₁, h1, hoff j h1 hj]
    have hz₂_off2 : ∀ j, (¬∃ i, g₂.wires i = j) → y j = z₂ j := by
      intro j hj; simp [z₂, hj]
    have hz₂_off1 : ∀ j, (¬∃ i, g₁.wires i = j) → z₂ j = x j := by
      intro j hj
      by_cases h2 : ∃ i, g₂.wires i = j
      · simp [z₂, h2]
      · simp [z₂, h2, hoff j hj h2]
    have hlhs : (∑ z, (g₁.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y z *
          (g₂.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x) =
        (g₁.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y z₁ *
          (g₂.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z₁ x := by
      refine Finset.sum_eq_single z₁ (fun z _ hz ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
      by_cases h1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j
      · by_cases h2 : ∀ j, (¬∃ i, g₂.wires i = j) → z j = x j
        · exfalso; apply hz; funext j
          by_cases hj1 : ∃ i, g₁.wires i = j
          · obtain ⟨i, rfl⟩ := hj1
            have hj2 : ¬∃ k, g₂.wires k = g₁.wires i := by
              rintro ⟨k, hk⟩; exact hdisj i k hk.symm
            simp [z₁, h2 _ hj2]
          · simp [z₁, hj1, (h1 j hj1).symm]
        · rw [PlacedGate.matrix_apply g₂ z x, ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
      · rw [PlacedGate.matrix_apply g₁ y z, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
    have hrhs : (∑ z, (g₂.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y z *
          (g₁.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x) =
        (g₂.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y z₂ *
          (g₁.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z₂ x := by
      refine Finset.sum_eq_single z₂ (fun z _ hz ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
      by_cases h2 : ∀ j, (¬∃ i, g₂.wires i = j) → y j = z j
      · by_cases h1 : ∀ j, (¬∃ i, g₁.wires i = j) → z j = x j
        · exfalso; apply hz; funext j
          by_cases hj2 : ∃ i, g₂.wires i = j
          · obtain ⟨i, rfl⟩ := hj2
            have hj1 : ¬∃ k, g₁.wires k = g₂.wires i := by
              rintro ⟨k, hk⟩; exact hdisj k i hk
            simp [z₂, h1 _ hj1]
          · simp [z₂, hj2, (h2 j hj2).symm]
        · rw [PlacedGate.matrix_apply g₁ z x, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), mul_zero]
      · rw [PlacedGate.matrix_apply g₂ y z, ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_mul]
    rw [hlhs, hrhs, PlacedGate.matrix_apply, PlacedGate.matrix_apply,
      PlacedGate.matrix_apply, PlacedGate.matrix_apply]
    have hcomp1 : z₁ ∘ g₁.wires = x ∘ g₁.wires := by funext i; simp [z₁]
    have hcomp2 : z₁ ∘ g₂.wires = y ∘ g₂.wires := by
      funext i
      have hne : ¬∃ k, g₁.wires k = g₂.wires i := by rintro ⟨k, hk⟩; exact hdisj k i hk
      simp [z₁, hne]
    have hcomp3 : z₂ ∘ g₂.wires = x ∘ g₂.wires := by funext i; simp [z₂]
    have hcomp4 : z₂ ∘ g₁.wires = y ∘ g₁.wires := by
      funext i
      have hne : ¬∃ k, g₂.wires k = g₁.wires i := by rintro ⟨k, hk⟩; exact hdisj i k hk.symm
      simp [z₂, hne]
    split_ifs
    rw [hcomp1, hcomp2, hcomp3, hcomp4, mul_comm]
  · push Not at hoff
    obtain ⟨j₀, hj1, hj2, hjne⟩ := hoff
    have hlhs : (∑ z, (g₁.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y z *
          (g₂.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hyz : y j₀ = z j₀
      · have hzx : z j₀ ≠ x j₀ := hyz ▸ hjne
        rw [PlacedGate.matrix_apply g₂ z x]; split_ifs with h2
        · exact absurd (h2 j₀ (fun ⟨i, hi⟩ ↦ hj2 i hi)) hzx
        · simp
      · rw [PlacedGate.matrix_apply g₁ y z]; split_ifs with h1
        · exact absurd (h1 j₀ (fun ⟨i, hi⟩ ↦ hj1 i hi)) hyz
        · simp
    have hrhs : (∑ z, (g₂.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y z *
          (g₁.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hyz : y j₀ = z j₀
      · have hzx : z j₀ ≠ x j₀ := hyz ▸ hjne
        rw [PlacedGate.matrix_apply g₁ z x]; split_ifs with h1
        · exact absurd (h1 j₀ (fun ⟨i, hi⟩ ↦ hj1 i hi)) hzx
        · simp
      · rw [PlacedGate.matrix_apply g₂ y z]; split_ifs with h2
        · exact absurd (h2 j₀ (fun ⟨i, hi⟩ ↦ hj2 i hi)) hyz
        · simp
    rw [hlhs, hrhs]

theorem cliffordTGate_commute_of_disjoint {n : ℕ} (g₁ g₂ : CliffordTGate n)
    (hdisj : Disjoint g₁.wireSet g₂.wireSet) :
    g₁.toPlacedGate.matrix * g₂.toPlacedGate.matrix =
      g₂.toPlacedGate.matrix * g₁.toPlacedGate.matrix := by
  refine placedGate_commute_of_disjoint g₁.toPlacedGate g₂.toPlacedGate fun i j hij ↦ ?_
  have h1 : g₁.toPlacedGate.wires i ∈ g₁.wireSet :=
    (CliffordTGate.mem_wireSet_iff_exists_wire g₁ _).mpr ⟨i, rfl⟩
  have h2 : g₁.toPlacedGate.wires i ∈ g₂.wireSet :=
    (CliffordTGate.mem_wireSet_iff_exists_wire g₂ _).mpr ⟨j, hij.symm⟩
  exact Finset.disjoint_left.mp hdisj h1 h2

/-! ### Layered Clifford+T circuits -/

/-- A **layered Clifford+T quantum circuit** on `n` qubits: a sequence of layers of elementary
Clifford+T gates where gates within each layer act on pairwise disjoint qubit sets. -/
@[ext]
structure LayeredCircuit (n : ℕ) where
  /-- Sequence of parallel gate layers, executed first to last. -/
  layers : List (List (CliffordTGate n))
  /-- Within every layer, all gates act on pairwise disjoint qubit sets. -/
  disjoint : ∀ L ∈ layers, L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)

namespace LayeredCircuit

variable {n m : ℕ}

/-- The empty layered circuit (identity unitary, depth `0`, `0` T-gates). -/
def empty (n : ℕ) : LayeredCircuit n :=
  ⟨[], by simp⟩

/-- A single layer of pairwise wire-disjoint elementary Clifford+T gates. -/
def ofLayer (L : List (CliffordTGate n))
    (hL : L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)) : LayeredCircuit n :=
  ⟨[L], by simpa using hL⟩

/-- A single-gate circuit of depth `1`. -/
def single (g : CliffordTGate n) : LayeredCircuit n :=
  ofLayer [g] (List.pairwise_singleton _ _)

/-- A sequential circuit placing each gate in its own depth-1 layer. -/
def ofList (gs : List (CliffordTGate n)) : LayeredCircuit n :=
  ⟨gs.map (fun g ↦ [g]), by
    intro L hL
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hL
    exact List.pairwise_singleton _ _⟩

/-- Compilation of a layered Clifford+T circuit to `Cslib.Quantum.Circuit n`. -/
noncomputable def toCircuit (C : LayeredCircuit n) : Circuit n :=
  C.layers.flatten.map CliffordTGate.toPlacedGate

/-- The unitary matrix of a layered Clifford+T circuit. -/
noncomputable def matrix (C : LayeredCircuit n) : unitaryGroup (Fin n → Bool) ℂ :=
  Circuit.matrix C.toCircuit

/-- The action of a layered Clifford+T circuit on `n`-qubit states. -/
noncomputable def eval (C : LayeredCircuit n) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  Circuit.eval C.toCircuit

/-- Total circuit depth (number of parallel gate layers). -/
def depth (C : LayeredCircuit n) : ℕ :=
  C.layers.length

/-- Total number of `T` and `T†` gates in the circuit. -/
def tCount (C : LayeredCircuit n) : ℕ :=
  (C.layers.flatten.filter CliffordTGate.isT).length

/-- Number of layers containing at least one `T` or `T†` gate. -/
def tDepth (C : LayeredCircuit n) : ℕ :=
  (C.layers.filter (fun L ↦ L.any CliffordTGate.isT)).length

/-- Number of layers containing at least one two-qubit Clifford or `T`/`T†` gate
(`main.tex:443`). -/
def cliffordDepth (C : LayeredCircuit n) : ℕ :=
  (C.layers.filter (fun L ↦ L.any CliffordTGate.isCliffordDepthGate)).length

/-- Total number of `CNOT` gates in the circuit. -/
def cnotCount (C : LayeredCircuit n) : ℕ :=
  (C.layers.flatten.filter CliffordTGate.isTwoQubit).length

/-- Set of all qubits touched by any gate in the circuit. -/
def wireSet (C : LayeredCircuit n) : Finset (Fin n) :=
  C.layers.flatten.foldr (fun g acc ↦ g.wireSet ∪ acc) ∅

/-- Sequential composition: run `C₁` followed by `C₂`. -/
def append (C₁ C₂ : LayeredCircuit n) : LayeredCircuit n :=
  ⟨C₁.layers ++ C₂.layers, fun L hL ↦ by
    rcases List.mem_append.mp hL with h1 | h2
    · exact C₁.disjoint L h1
    · exact C₂.disjoint L h2⟩

/-- Adjoint (inverse) circuit: reverse layers and take gatewise adjoints. -/
def dagger (C : LayeredCircuit n) : LayeredCircuit n :=
  ⟨C.layers.reverse.map (List.map CliffordTGate.adjoint), fun L hL ↦ by
    obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
    have hdisj := C.disjoint L₀ (List.mem_reverse.mp hL₀)
    exact List.pairwise_map.mpr (hdisj.imp fun h ↦ by simpa using h)⟩

/-- Embed a circuit on `m` qubits into `n` qubits via wire embedding `e : Fin m ↪ Fin n`. -/
def mapWires (e : Fin m ↪ Fin n) (C : LayeredCircuit m) : LayeredCircuit n :=
  ⟨C.layers.map (List.map (CliffordTGate.mapWires e)), fun L hL ↦ by
    obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
    exact List.pairwise_map.mpr ((C.disjoint L₀ hL₀).imp fun h ↦ by
      rw [CliffordTGate.wireSet_mapWires, CliffordTGate.wireSet_mapWires]
      exact (Finset.disjoint_map e).mpr h)⟩

private def zipLayers {n : ℕ} :
    List (List (CliffordTGate n)) → List (List (CliffordTGate n)) → List (List (CliffordTGate n))
  | [], ls₂ => ls₂
  | ls₁, [] => ls₁
  | l₁ :: ls₁, l₂ :: ls₂ => (l₁ ++ l₂) :: zipLayers ls₁ ls₂

theorem mem_wireSet_iff {C : LayeredCircuit n} {q : Fin n} :
    q ∈ C.wireSet ↔ ∃ g ∈ C.layers.flatten, q ∈ g.wireSet := by
  unfold wireSet
  induction C.layers.flatten with
  | nil => simp
  | cons g gs ih => simp [ih]

private theorem zipLayers_length (ls₁ ls₂ : List (List (CliffordTGate n))) :
    (zipLayers ls₁ ls₂).length = max ls₁.length ls₂.length := by
  induction ls₁ generalizing ls₂ with
  | nil => simp [zipLayers]
  | cons l₁ ls₁ ih =>
    cases ls₂ with
    | nil => simp [zipLayers]
    | cons l₂ ls₂ => simp [zipLayers, ih]

private theorem zipLayers_mem_disjoint (ls₁ ls₂ : List (List (CliffordTGate n)))
    (hd₁ : ∀ L ∈ ls₁, L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet))
    (hd₂ : ∀ L ∈ ls₂, L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet))
    (hcross : ∀ g₁ ∈ ls₁.flatten, ∀ g₂ ∈ ls₂.flatten, Disjoint g₁.wireSet g₂.wireSet) :
    ∀ L ∈ zipLayers ls₁ ls₂, L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet) := by
  induction ls₁ generalizing ls₂ with
  | nil => exact hd₂
  | cons l₁ ls₁ ih =>
    cases ls₂ with
    | nil => exact hd₁
    | cons l₂ ls₂ =>
      intro L hL
      simp only [zipLayers, List.mem_cons] at hL
      rcases hL with rfl | hL
      · rw [List.pairwise_append]
        refine ⟨hd₁ l₁ (List.mem_cons_self ..), hd₂ l₂ (List.mem_cons_self ..), fun a ha b hb ↦ ?_⟩
        exact hcross a (List.mem_flatten.mpr ⟨l₁, List.mem_cons_self .., ha⟩)
          b (List.mem_flatten.mpr ⟨l₂, List.mem_cons_self .., hb⟩)
      · exact ih ls₂
          (fun L' hL' ↦ hd₁ L' (List.mem_cons_of_mem _ hL'))
          (fun L' hL' ↦ hd₂ L' (List.mem_cons_of_mem _ hL'))
          (fun a ha b hb ↦ hcross a
            (by rw [List.flatten_cons]; exact List.mem_append_right _ ha)
            b (by rw [List.flatten_cons]; exact List.mem_append_right _ hb))
          L hL

/-- Parallel composition of two layered circuits on disjoint wire sets. -/
def parallel (C₁ C₂ : LayeredCircuit n) (hdisj : Disjoint C₁.wireSet C₂.wireSet) :
    LayeredCircuit n :=
  ⟨zipLayers C₁.layers C₂.layers,
    zipLayers_mem_disjoint C₁.layers C₂.layers C₁.disjoint C₂.disjoint fun g₁ hg₁ g₂ hg₂ ↦ by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact Finset.disjoint_left.mp hdisj
        (mem_wireSet_iff.mpr ⟨g₁, hg₁, hq1⟩)
        (mem_wireSet_iff.mpr ⟨g₂, hg₂, hq2⟩)⟩

theorem isOver_cliffordTSet (C : LayeredCircuit n) :
    Circuit.IsOver cliffordTSet C.toCircuit := by
  intro pg hpg
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hpg
  exact g.toPlacedGate_mem_cliffordTSet

@[simp] theorem depth_empty : (empty n).depth = 0 := by rfl
@[simp] theorem tCount_empty : (empty n).tCount = 0 := by rfl
@[simp] theorem tDepth_empty : (empty n).tDepth = 0 := by rfl
@[simp] theorem cliffordDepth_empty : (empty n).cliffordDepth = 0 := by rfl
@[simp] theorem cnotCount_empty : (empty n).cnotCount = 0 := by rfl
@[simp] theorem matrix_empty : (empty n).matrix = 1 := by rfl
@[simp] theorem eval_empty (ψ : Qubits n) : (empty n).eval ψ = ψ := by
  simp [eval, toCircuit, empty]

@[simp] theorem depth_single (g : CliffordTGate n) : (single g).depth = 1 := by rfl
@[simp] theorem tCount_single (g : CliffordTGate n) :
    (single g).tCount = if g.isT then 1 else 0 := by
  cases hg : g.isT <;> simp [single, ofLayer, tCount, hg]

@[simp] theorem tDepth_single (g : CliffordTGate n) :
    (single g).tDepth = if g.isT then 1 else 0 := by
  cases hg : g.isT <;> simp [single, ofLayer, tDepth, hg]

@[simp] theorem cliffordDepth_single (g : CliffordTGate n) :
    (single g).cliffordDepth = if g.isCliffordDepthGate then 1 else 0 := by
  cases hg : g.isCliffordDepthGate <;> simp [single, ofLayer, cliffordDepth, hg]

@[simp] theorem cnotCount_single (g : CliffordTGate n) :
    (single g).cnotCount = if g.isTwoQubit then 1 else 0 := by
  cases hg : g.isTwoQubit <;> simp [single, ofLayer, cnotCount, hg]

@[simp] theorem eval_single (g : CliffordTGate n) (ψ : Qubits n) :
    (single g).eval ψ = g.toPlacedGate.eval ψ := by
  simp [single, ofLayer, eval, toCircuit]

@[simp] theorem wireSet_single (g : CliffordTGate n) : (single g).wireSet = g.wireSet := by
  simp [single, ofLayer, wireSet]

@[simp] theorem depth_ofLayer (L : List (CliffordTGate n))
    (hL : L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)) :
    (ofLayer L hL).depth = 1 := by rfl
@[simp] theorem tCount_ofLayer (L : List (CliffordTGate n))
    (hL : L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)) :
    (ofLayer L hL).tCount = (L.filter CliffordTGate.isT).length := by simp [ofLayer, tCount]
@[simp] theorem tDepth_ofLayer (L : List (CliffordTGate n))
    (hL : L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)) :
    (ofLayer L hL).tDepth = if L.any CliffordTGate.isT then 1 else 0 := by
  cases h : L.any CliffordTGate.isT <;> simp [ofLayer, tDepth, h]
@[simp] theorem cliffordDepth_ofLayer (L : List (CliffordTGate n))
    (hL : L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)) :
    (ofLayer L hL).cliffordDepth = if L.any CliffordTGate.isCliffordDepthGate then 1 else 0 := by
  cases h : L.any CliffordTGate.isCliffordDepthGate <;> simp [ofLayer, cliffordDepth, h]
@[simp] theorem cnotCount_ofLayer (L : List (CliffordTGate n))
    (hL : L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)) :
    (ofLayer L hL).cnotCount = (L.filter CliffordTGate.isTwoQubit).length := by
  simp [ofLayer, cnotCount]
@[simp] theorem eval_ofLayer (L : List (CliffordTGate n))
    (hL : L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)) (ψ : Qubits n) :
    (ofLayer L hL).eval ψ = Circuit.eval (L.map CliffordTGate.toPlacedGate) ψ := by
  simp [ofLayer, eval, toCircuit]

private theorem flatten_map_singleton {α : Type*} (l : List α) :
    (l.map fun x ↦ [x]).flatten = l := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

@[simp] theorem depth_ofList (gs : List (CliffordTGate n)) : (ofList gs).depth = gs.length := by
  simp [ofList, depth]
@[simp] theorem tCount_ofList (gs : List (CliffordTGate n)) :
    (ofList gs).tCount = (gs.filter CliffordTGate.isT).length := by
  rw [ofList, tCount, flatten_map_singleton]
@[simp] theorem tDepth_ofList (gs : List (CliffordTGate n)) :
    (ofList gs).tDepth = (gs.filter CliffordTGate.isT).length := by
  simp [ofList, tDepth, List.filter_map, Function.comp_def]
@[simp] theorem cliffordDepth_ofList (gs : List (CliffordTGate n)) :
    (ofList gs).cliffordDepth = (gs.filter CliffordTGate.isCliffordDepthGate).length := by
  simp [ofList, cliffordDepth, List.filter_map, Function.comp_def]
@[simp] theorem cnotCount_ofList (gs : List (CliffordTGate n)) :
    (ofList gs).cnotCount = (gs.filter CliffordTGate.isTwoQubit).length := by
  rw [ofList, cnotCount, flatten_map_singleton]
@[simp] theorem matrix_ofList (gs : List (CliffordTGate n)) :
    (ofList gs).matrix = Circuit.matrix (gs.map CliffordTGate.toPlacedGate) := by
  rw [ofList, matrix, toCircuit, flatten_map_singleton]
@[simp] theorem eval_ofList (gs : List (CliffordTGate n)) (ψ : Qubits n) :
    (ofList gs).eval ψ = Circuit.eval (gs.map CliffordTGate.toPlacedGate) ψ := by
  rw [ofList, eval, toCircuit, flatten_map_singleton]

theorem depth_mk (ls : List (List (CliffordTGate n))) (hd) :
    (LayeredCircuit.mk ls hd).depth = ls.length := by rfl
theorem tCount_mk (ls : List (List (CliffordTGate n))) (hd) :
    (LayeredCircuit.mk ls hd).tCount = (ls.flatten.filter CliffordTGate.isT).length := by rfl
theorem tDepth_mk (ls : List (List (CliffordTGate n))) (hd) :
    (LayeredCircuit.mk ls hd).tDepth = (ls.filter (fun L ↦ L.any CliffordTGate.isT)).length := by
  rfl
theorem eval_mk (ls : List (List (CliffordTGate n))) (hd) (ψ : Qubits n) :
    (LayeredCircuit.mk ls hd).eval ψ = Circuit.eval (ls.flatten.map CliffordTGate.toPlacedGate) ψ :=
  by rfl
theorem layers_length (C : LayeredCircuit n) : C.layers.length = C.depth := by rfl
theorem tCount_eq (C : LayeredCircuit n) :
    C.tCount = (C.layers.flatten.filter CliffordTGate.isT).length := by rfl
theorem cnotCount_eq (C : LayeredCircuit n) :
    C.cnotCount = (C.layers.flatten.filter CliffordTGate.isTwoQubit).length := by rfl
theorem layers_empty : (empty n).layers = [] := by rfl
theorem layers_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).layers = C₁.layers ++ C₂.layers := by rfl
theorem layers_ofLayer (L : List (CliffordTGate n)) (hL) : (ofLayer L hL).layers = [L] := by rfl
theorem layers_single (g : CliffordTGate n) : (single g).layers = [[g]] := by rfl
theorem layers_mapWires (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).layers = C.layers.map (List.map (CliffordTGate.mapWires e)) := by rfl
theorem matrix_eq (C : LayeredCircuit n) :
    C.matrix = Circuit.matrix (C.layers.flatten.map CliffordTGate.toPlacedGate) := by rfl
theorem mem_wireSet_ofLayer (L : List (CliffordTGate n))
    (hL : L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)) (q : Fin n) :
    q ∈ (ofLayer L hL).wireSet ↔ ∃ g ∈ L, q ∈ g.wireSet := by
  simp [mem_wireSet_iff, ofLayer]

theorem eval_ket_apply (C : LayeredCircuit n) (x y : Fin n → Bool) :
    (C.eval (ket x)).ofLp y = (C.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x :=
  Circuit.eval_ket_apply C.toCircuit x y

@[simp] theorem depth_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).depth = C₁.depth + C₂.depth := List.length_append
@[simp] theorem tCount_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).tCount = C₁.tCount + C₂.tCount := by
  simp [tCount, append, List.flatten_append, List.filter_append]
@[simp] theorem tDepth_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).tDepth = C₁.tDepth + C₂.tDepth := by simp [tDepth, append, List.filter_append]
@[simp] theorem cliffordDepth_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).cliffordDepth = C₁.cliffordDepth + C₂.cliffordDepth := by
  simp [cliffordDepth, append, List.filter_append]
@[simp] theorem cnotCount_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).cnotCount = C₁.cnotCount + C₂.cnotCount := by
  simp [cnotCount, append, List.flatten_append, List.filter_append]
@[simp] theorem toCircuit_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).toCircuit = C₁.toCircuit ++ C₂.toCircuit := by
  simp [toCircuit, append, List.flatten_append]
@[simp] theorem matrix_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).matrix = C₂.matrix * C₁.matrix := by simp [matrix, toCircuit_append]
@[simp] theorem eval_append (C₁ C₂ : LayeredCircuit n) (ψ : Qubits n) :
    (C₁.append C₂).eval ψ = C₂.eval (C₁.eval ψ) := by
  simp [eval, toCircuit_append, Circuit.eval_append]
@[simp] theorem wireSet_empty : (empty n).wireSet = ∅ := by rfl
@[simp] theorem wireSet_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).wireSet = C₁.wireSet ∪ C₂.wireSet := by
  ext q; simp only [mem_wireSet_iff, Finset.mem_union, append, List.flatten_append,
    List.mem_append, or_and_right, exists_or]

@[simp] theorem wireSet_dagger (C : LayeredCircuit n) : C.dagger.wireSet = C.wireSet := by
  ext q; simp only [mem_wireSet_iff, dagger, List.mem_flatten, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨g, ⟨_, ⟨L, hL, rfl⟩, hg⟩, hq⟩
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact ⟨g₀, ⟨L, hL, hg₀⟩, by simpa using hq⟩
  · rintro ⟨g₀, ⟨L, hL, hg₀⟩, hq⟩
    exact ⟨g₀.adjoint, ⟨L.map CliffordTGate.adjoint, ⟨L, hL, rfl⟩,
      List.mem_map_of_mem hg₀⟩, by simpa using hq⟩

private theorem filter_dagger_length (p : CliffordTGate n → Bool)
    (hp : ∀ g, p g.adjoint = p g) (ls : List (List (CliffordTGate n))) :
    (((ls.reverse.map (List.map CliffordTGate.adjoint)).flatten).filter p).length =
      (ls.flatten.filter p).length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.filter_append,
      List.length_append, ih, List.filter_map, List.length_map]
    have hl : (l.filter (p ∘ CliffordTGate.adjoint)).length = (l.filter p).length := by
      congr 1; exact List.filter_congr fun g _ ↦ by simp [hp g]
    omega

private theorem filter_any_dagger_length (p : CliffordTGate n → Bool)
    (hp : ∀ g, p g.adjoint = p g) (ls : List (List (CliffordTGate n))) :
    ((ls.reverse.map (List.map CliffordTGate.adjoint)).filter (fun L ↦ L.any p)).length =
      (ls.filter (fun L ↦ L.any p)).length := by
  simp only [List.filter_map, List.length_map, List.filter_reverse, List.length_reverse]
  congr 1; exact List.filter_congr fun L _ ↦ by
    simp only [Function.comp_apply, List.any_map]; congr 1; funext g; simp [hp g]

@[simp] theorem depth_dagger (C : LayeredCircuit n) : C.dagger.depth = C.depth := by
  simp [depth, dagger]
@[simp] theorem tCount_dagger (C : LayeredCircuit n) : C.dagger.tCount = C.tCount :=
  filter_dagger_length CliffordTGate.isT CliffordTGate.isT_adjoint C.layers
@[simp] theorem cnotCount_dagger (C : LayeredCircuit n) : C.dagger.cnotCount = C.cnotCount :=
  filter_dagger_length CliffordTGate.isTwoQubit CliffordTGate.isTwoQubit_adjoint C.layers
@[simp] theorem tDepth_dagger (C : LayeredCircuit n) : C.dagger.tDepth = C.tDepth :=
  filter_any_dagger_length CliffordTGate.isT CliffordTGate.isT_adjoint C.layers
@[simp] theorem cliffordDepth_dagger (C : LayeredCircuit n) :
    C.dagger.cliffordDepth = C.cliffordDepth :=
  filter_any_dagger_length CliffordTGate.isCliffordDepthGate
    CliffordTGate.isCliffordDepthGate_adjoint C.layers

private theorem circuit_matrix_layer_reverse_eq (L : List (CliffordTGate n))
    (hL : L.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)) :
    Circuit.matrix ((L.map CliffordTGate.adjoint).map CliffordTGate.toPlacedGate) =
      (Circuit.matrix (L.map CliffordTGate.toPlacedGate))⁻¹ := by
  induction L with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hg, hgs⟩ := List.pairwise_cons.mp hL
    simp only [List.map_cons, Circuit.matrix_cons, ih hgs, _root_.mul_inv_rev,
      CliffordTGate.matrix_adjoint]
    have hcomm : ∀ hs : List (CliffordTGate n),
        (∀ g' ∈ hs, Disjoint g.wireSet g'.wireSet) →
        (Circuit.matrix (hs.map CliffordTGate.toPlacedGate))⁻¹ * g.toPlacedGate.matrix⁻¹ =
          g.toPlacedGate.matrix⁻¹ * (Circuit.matrix (hs.map CliffordTGate.toPlacedGate))⁻¹ := by
      intro hs hhs
      induction hs with
      | nil => simp
      | cons g' gs' ih' =>
        simp only [List.map_cons, Circuit.matrix_cons, _root_.mul_inv_rev]
        have h1 : g'.toPlacedGate.matrix⁻¹ * g.toPlacedGate.matrix⁻¹ =
            g.toPlacedGate.matrix⁻¹ * g'.toPlacedGate.matrix⁻¹ := by
          rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev,
            cliffordTGate_commute_of_disjoint g g' (hhs g' (List.mem_cons_self ..))]
        rw [mul_assoc, ih' (fun x hx ↦ hhs x (List.mem_cons_of_mem _ hx)), ← mul_assoc, h1,
          mul_assoc]
    exact hcomm gs hg

theorem matrix_dagger (C : LayeredCircuit n) : C.dagger.matrix = C.matrix⁻¹ := by
  rcases C with ⟨ls, hdisj⟩
  unfold matrix toCircuit dagger
  dsimp only
  induction ls with
  | nil => simp
  | cons L ls ih =>
    have hL := hdisj L (List.mem_cons_self ..)
    have hls : ∀ L' ∈ ls, L'.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet) :=
      fun L' hL' ↦ hdisj L' (List.mem_cons_of_mem _ hL')
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, Circuit.matrix_append,
      _root_.mul_inv_rev]
    rw [ih hls, circuit_matrix_layer_reverse_eq L hL]

theorem eval_dagger_eval (C : LayeredCircuit n) (ψ : Qubits n) :
    C.dagger.eval (C.eval ψ) = ψ := by
  rw [← eval_append, eval, Circuit.eval, ← matrix, matrix_append, matrix_dagger, inv_mul_cancel,
    unitaryEquiv_one]

theorem eval_eval_dagger (C : LayeredCircuit n) (ψ : Qubits n) :
    C.eval (C.dagger.eval ψ) = ψ := by
  rw [← eval_append, eval, Circuit.eval, ← matrix, matrix_append, matrix_dagger, mul_inv_cancel,
    unitaryEquiv_one]

@[simp] theorem depth_mapWires (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).depth = C.depth := by
  simp [depth, mapWires]

@[simp] theorem dagger_mapWires (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).dagger = C.dagger.mapWires e := by
  apply LayeredCircuit.ext
  simp only [dagger, mapWires, List.map_reverse, List.map_map]
  congr 1; apply List.map_congr_left; intro L _
  simp only [Function.comp_apply, List.map_map]
  apply List.map_congr_left; intro g _; cases g <;> rfl

@[simp] theorem tCount_mapWires (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).tCount = C.tCount := by
  unfold tCount mapWires
  dsimp only
  induction C.layers with
  | nil => simp
  | cons L ls ih =>
    simp only [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, ih,
      List.filter_map, List.length_map]
    congr 2
    exact List.filter_congr fun g _ ↦ by simp

@[simp] theorem tDepth_mapWires (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).tDepth = C.tDepth := by
  simp only [tDepth, mapWires, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun L _ ↦ ?_
  simp only [Function.comp_apply, List.any_map]
  congr 1; funext g; simp

@[simp] theorem cliffordDepth_mapWires (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).cliffordDepth = C.cliffordDepth := by
  simp only [cliffordDepth, mapWires, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun L _ ↦ ?_
  simp only [Function.comp_apply, List.any_map]
  congr 1; funext g; simp

@[simp] theorem cnotCount_mapWires (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).cnotCount = C.cnotCount := by
  unfold cnotCount mapWires
  dsimp only
  induction C.layers with
  | nil => simp
  | cons L ls ih =>
    simp only [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, ih,
      List.filter_map, List.length_map]
    congr 2
    exact List.filter_congr fun g _ ↦ by simp

@[simp] theorem wireSet_mapWires (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).wireSet = C.wireSet.map e := by
  ext q
  rw [mem_wireSet_iff, Finset.mem_map]
  constructor
  · rintro ⟨g, hg, hq⟩
    simp only [mapWires, List.mem_flatten, List.mem_map] at hg
    obtain ⟨_, ⟨L, hL, rfl⟩, hg'⟩ := hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
    rw [CliffordTGate.wireSet_mapWires, Finset.mem_map] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    exact ⟨q₀, mem_wireSet_iff.mpr ⟨g₀, List.mem_flatten.mpr ⟨L, hL, hg₀⟩, hq₀⟩, rfl⟩
  · rintro ⟨q₀, hq₀, rfl⟩
    obtain ⟨g₀, hg₀, hq₀'⟩ := mem_wireSet_iff.mp hq₀
    obtain ⟨L, hL, hg₀'⟩ := List.mem_flatten.mp hg₀
    refine ⟨g₀.mapWires e, ?_, by
      rw [CliffordTGate.wireSet_mapWires]; exact Finset.mem_map_of_mem _ hq₀'⟩
    simp only [mapWires, List.mem_flatten]
    exact ⟨L.map (CliffordTGate.mapWires e), List.mem_map_of_mem hL, List.mem_map_of_mem hg₀'⟩

theorem toCircuit_mapWires (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).toCircuit = Circuit.mapWires e C.toCircuit := by
  unfold toCircuit mapWires
  dsimp only
  induction C.layers with
  | nil => simp
  | cons L ls ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append] at ih ⊢
    have hmap : ∀ c₁ c₂ : Circuit m,
        Circuit.mapWires e (c₁ ++ c₂) = Circuit.mapWires e c₁ ++ Circuit.mapWires e c₂ := by
      intro c₁ c₂; induction c₁ with
      | nil => simp
      | cons g gs ihc => simp [ihc]
    rw [hmap, ← ih]
    congr 1
    induction L with
    | nil => simp
    | cons g gs ihg => simp [CliffordTGate.toPlacedGate_mapWires, ihg]

theorem matrix_mapWires (e : Fin m ↪ Fin n) (C : LayeredCircuit m) (y x : Fin n → Bool) :
    ((C.mapWires e).matrix : Matrix _ _ ℂ) y x =
      if AgreeOff e y x then (C.matrix : Matrix _ _ ℂ) (y ∘ e) (x ∘ e) else 0 := by
  rw [matrix, toCircuit_mapWires]
  exact Circuit.matrix_mapWires e C.toCircuit y x

theorem eval_mapWires_ket_of_phased {e : Fin m ↪ Fin n} {C : LayeredCircuit m}
    {c : (Fin m → Bool) → ℂ} {f : (Fin m → Bool) → Fin m → Bool}
    (hC : ∀ z, C.eval (ket z) = c z • ket (f z)) (x : Fin n → Bool) :
    (C.mapWires e).eval (ket x) = c (x ∘ e) • ket (glue e (f (x ∘ e)) x) := by
  ext y
  rw [eval_ket_apply, matrix_mapWires, WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  by_cases hoff : AgreeOff e y x
  · simp only [hoff, ↓reduceIte]
    rw [← eval_ket_apply, hC (x ∘ e), WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
    have hiff : y ∘ e = f (x ∘ e) ↔ y = glue e (f (x ∘ e)) x :=
      ⟨fun h ↦ by rw [← h, glue_comp_of_agreeOff hoff], fun h ↦ by rw [h, glue_comp]⟩
    rw [if_congr hiff rfl rfl]
  · have hne : y ≠ glue e (f (x ∘ e)) x := fun h ↦ hoff (h ▸ agreeOff_glue e _ x)
    simp only [hoff, hne, ↓reduceIte, mul_zero]

theorem eval_mapWires_ket_of_classical {e : Fin m ↪ Fin n} {C : LayeredCircuit m}
    {f : (Fin m → Bool) → Fin m → Bool}
    (hC : ∀ z, C.eval (ket z) = ket (f z)) (x : Fin n → Bool) :
    (C.mapWires e).eval (ket x) = ket (glue e (f (x ∘ e)) x) := by
  simpa using eval_mapWires_ket_of_phased (e := e) (c := fun _ ↦ 1) (fun z ↦ by simp [hC z]) x

@[simp] theorem depth_parallel (C₁ C₂ : LayeredCircuit n) (hdisj : Disjoint C₁.wireSet C₂.wireSet) :
    (parallel C₁ C₂ hdisj).depth = max C₁.depth C₂.depth :=
  zipLayers_length C₁.layers C₂.layers

private theorem filter_zipLayers (p : CliffordTGate n → Bool)
    (ls₁ ls₂ : List (List (CliffordTGate n))) :
    ((zipLayers ls₁ ls₂).flatten.filter p).length =
      (ls₁.flatten.filter p).length + (ls₂.flatten.filter p).length := by
  induction ls₁ generalizing ls₂ with
  | nil => simp [zipLayers]
  | cons l₁ ls₁ ih =>
    cases ls₂ with
    | nil => simp [zipLayers]
    | cons l₂ ls₂ =>
      simp only [zipLayers, List.flatten_cons, List.filter_append, List.length_append]
      have := ih ls₂; omega

theorem tCount_parallel (C₁ C₂ : LayeredCircuit n) (hdisj : Disjoint C₁.wireSet C₂.wireSet) :
    (parallel C₁ C₂ hdisj).tCount = C₁.tCount + C₂.tCount :=
  filter_zipLayers CliffordTGate.isT C₁.layers C₂.layers

theorem cnotCount_parallel (C₁ C₂ : LayeredCircuit n) (hdisj : Disjoint C₁.wireSet C₂.wireSet) :
    (parallel C₁ C₂ hdisj).cnotCount = C₁.cnotCount + C₂.cnotCount :=
  filter_zipLayers CliffordTGate.isTwoQubit C₁.layers C₂.layers

private theorem zipLayers_filter_any_le (p : CliffordTGate n → Bool)
    (ls₁ ls₂ : List (List (CliffordTGate n))) :
    ((zipLayers ls₁ ls₂).filter (fun L ↦ L.any p)).length ≤
      (ls₁.filter (fun L ↦ L.any p)).length + (ls₂.filter (fun L ↦ L.any p)).length := by
  induction ls₁ generalizing ls₂ with
  | nil => simp [zipLayers]
  | cons l₁ ls₁ ih =>
    cases ls₂ with
    | nil => simp [zipLayers]
    | cons l₂ ls₂ =>
      simp only [zipLayers, List.filter_cons, List.any_append]
      have hrec := ih ls₂
      cases l₁.any p <;> cases l₂.any p <;>
        simp only [Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega

private theorem zipLayers_filter_any_le_max_depth (p : CliffordTGate n → Bool)
    (ls₁ ls₂ : List (List (CliffordTGate n))) :
    ((zipLayers ls₁ ls₂).filter (fun L ↦ L.any p)).length ≤ max ls₁.length ls₂.length := by
  rw [← zipLayers_length]
  exact List.length_filter_le _ _

theorem tDepth_parallel_le_add (C₁ C₂ : LayeredCircuit n) (hdisj : Disjoint C₁.wireSet C₂.wireSet) :
    (parallel C₁ C₂ hdisj).tDepth ≤ C₁.tDepth + C₂.tDepth :=
  zipLayers_filter_any_le CliffordTGate.isT C₁.layers C₂.layers

theorem tDepth_parallel_le_depth (C₁ C₂ : LayeredCircuit n)
    (hdisj : Disjoint C₁.wireSet C₂.wireSet) :
    (parallel C₁ C₂ hdisj).tDepth ≤ max C₁.depth C₂.depth :=
  zipLayers_filter_any_le_max_depth CliffordTGate.isT C₁.layers C₂.layers

theorem cliffordDepth_parallel_le_add (C₁ C₂ : LayeredCircuit n)
    (hdisj : Disjoint C₁.wireSet C₂.wireSet) :
    (parallel C₁ C₂ hdisj).cliffordDepth ≤ C₁.cliffordDepth + C₂.cliffordDepth :=
  zipLayers_filter_any_le CliffordTGate.isCliffordDepthGate C₁.layers C₂.layers

theorem cliffordDepth_parallel_le_depth (C₁ C₂ : LayeredCircuit n)
    (hdisj : Disjoint C₁.wireSet C₂.wireSet) :
    (parallel C₁ C₂ hdisj).cliffordDepth ≤ max C₁.depth C₂.depth :=
  zipLayers_filter_any_le_max_depth CliffordTGate.isCliffordDepthGate C₁.layers C₂.layers

private theorem circuit_matrix_commute_of_disjoint (gs₁ gs₂ : List (CliffordTGate n))
    (hcross : ∀ g₁ ∈ gs₁, ∀ g₂ ∈ gs₂, Disjoint g₁.wireSet g₂.wireSet) :
    Circuit.matrix (gs₁.map CliffordTGate.toPlacedGate) *
      Circuit.matrix (gs₂.map CliffordTGate.toPlacedGate) =
    Circuit.matrix (gs₂.map CliffordTGate.toPlacedGate) *
      Circuit.matrix (gs₁.map CliffordTGate.toPlacedGate) := by
  induction gs₁ with
  | nil => simp
  | cons g₁ gs₁ ih =>
    simp only [List.map_cons, Circuit.matrix_cons]
    have h1 : g₁.toPlacedGate.matrix * Circuit.matrix (gs₂.map CliffordTGate.toPlacedGate) =
        Circuit.matrix (gs₂.map CliffordTGate.toPlacedGate) * g₁.toPlacedGate.matrix := by
      clear ih
      induction gs₂ with
      | nil => simp
      | cons g₂ gs₂ ih₂ =>
        simp only [List.map_cons, Circuit.matrix_cons]
        rw [← mul_assoc,
          ih₂ (fun a ha b hb ↦ hcross a ha b (List.mem_cons_of_mem _ hb)),
          mul_assoc,
          cliffordTGate_commute_of_disjoint g₁ g₂
            (hcross g₁ (List.mem_cons_self ..) g₂ (List.mem_cons_self ..)),
          ← mul_assoc]
    rw [mul_assoc, h1, ← mul_assoc,
      ih (fun a ha b hb ↦ hcross a (List.mem_cons_of_mem _ ha) b hb), mul_assoc]

private theorem circuit_matrix_zipLayers (ls₁ ls₂ : List (List (CliffordTGate n)))
    (hcross : ∀ g₁ ∈ ls₁.flatten, ∀ g₂ ∈ ls₂.flatten, Disjoint g₁.wireSet g₂.wireSet) :
    Circuit.matrix ((zipLayers ls₁ ls₂).flatten.map CliffordTGate.toPlacedGate) =
      Circuit.matrix (ls₂.flatten.map CliffordTGate.toPlacedGate) *
        Circuit.matrix (ls₁.flatten.map CliffordTGate.toPlacedGate) := by
  induction ls₁ generalizing ls₂ with
  | nil => simp [zipLayers]
  | cons l₁ ls₁ ih =>
    cases ls₂ with
    | nil => simp [zipLayers]
    | cons l₂ ls₂ =>
      simp only [zipLayers, List.flatten_cons, List.map_append, Circuit.matrix_append]
      have hrec := ih ls₂ (fun a ha b hb ↦ hcross a
        (by rw [List.flatten_cons]; exact List.mem_append_right _ ha)
        b (by rw [List.flatten_cons]; exact List.mem_append_right _ hb))
      rw [hrec]
      have hcomm : Circuit.matrix (ls₁.flatten.map CliffordTGate.toPlacedGate) *
          Circuit.matrix (l₂.map CliffordTGate.toPlacedGate) =
          Circuit.matrix (l₂.map CliffordTGate.toPlacedGate) *
          Circuit.matrix (ls₁.flatten.map CliffordTGate.toPlacedGate) :=
        circuit_matrix_commute_of_disjoint ls₁.flatten l₂ fun a ha b hb ↦
          hcross a (by rw [List.flatten_cons]; exact List.mem_append_right _ ha)
            b (by rw [List.flatten_cons]; exact List.mem_append_left _ hb)
      calc Circuit.matrix (ls₂.flatten.map CliffordTGate.toPlacedGate) *
            Circuit.matrix (ls₁.flatten.map CliffordTGate.toPlacedGate) *
            (Circuit.matrix (l₂.map CliffordTGate.toPlacedGate) *
              Circuit.matrix (l₁.map CliffordTGate.toPlacedGate))
          = Circuit.matrix (ls₂.flatten.map CliffordTGate.toPlacedGate) *
            (Circuit.matrix (ls₁.flatten.map CliffordTGate.toPlacedGate) *
              Circuit.matrix (l₂.map CliffordTGate.toPlacedGate)) *
            Circuit.matrix (l₁.map CliffordTGate.toPlacedGate) := by group
        _ = Circuit.matrix (ls₂.flatten.map CliffordTGate.toPlacedGate) *
            (Circuit.matrix (l₂.map CliffordTGate.toPlacedGate) *
              Circuit.matrix (ls₁.flatten.map CliffordTGate.toPlacedGate)) *
            Circuit.matrix (l₁.map CliffordTGate.toPlacedGate) := by rw [hcomm]
        _ = Circuit.matrix (ls₂.flatten.map CliffordTGate.toPlacedGate) *
            Circuit.matrix (l₂.map CliffordTGate.toPlacedGate) *
            (Circuit.matrix (ls₁.flatten.map CliffordTGate.toPlacedGate) *
              Circuit.matrix (l₁.map CliffordTGate.toPlacedGate)) := by group

theorem matrix_parallel (C₁ C₂ : LayeredCircuit n) (hdisj : Disjoint C₁.wireSet C₂.wireSet) :
    (parallel C₁ C₂ hdisj).matrix = C₂.matrix * C₁.matrix :=
  circuit_matrix_zipLayers C₁.layers C₂.layers fun g₁ hg₁ g₂ hg₂ ↦
    Finset.disjoint_left.mpr fun _ hq1 hq2 ↦
      Finset.disjoint_left.mp hdisj (mem_wireSet_iff.mpr ⟨g₁, hg₁, hq1⟩)
        (mem_wireSet_iff.mpr ⟨g₂, hg₂, hq2⟩)

theorem eval_parallel (C₁ C₂ : LayeredCircuit n) (hdisj : Disjoint C₁.wireSet C₂.wireSet)
    (ψ : Qubits n) :
    (parallel C₁ C₂ hdisj).eval ψ = C₂.eval (C₁.eval ψ) := by
  change unitaryEquiv (parallel C₁ C₂ hdisj).matrix ψ =
    unitaryEquiv C₂.matrix (unitaryEquiv C₁.matrix ψ)
  rw [matrix_parallel, unitaryEquiv_mul]

private theorem mem_zipLayers_flatten {g : CliffordTGate n}
    (ls₁ ls₂ : List (List (CliffordTGate n)))
    (hg : g ∈ (zipLayers ls₁ ls₂).flatten) : g ∈ ls₁.flatten ∨ g ∈ ls₂.flatten := by
  induction ls₁ generalizing ls₂ with
  | nil => exact Or.inr hg
  | cons l₁ ls₁' ihz =>
    cases ls₂ with
    | nil => exact Or.inl hg
    | cons l₂ ls₂' =>
      simp only [zipLayers, List.flatten_cons, List.mem_append] at hg ⊢
      rcases hg with (h1 | h2) | hrest
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h2)
      · exact (ihz ls₂' hrest).imp Or.inr Or.inr

theorem mem_wireSet_parallel_iff {C₁ C₂ : LayeredCircuit n}
    (hdisj : Disjoint C₁.wireSet C₂.wireSet) {q : Fin n} :
    q ∈ (parallel C₁ C₂ hdisj).wireSet → q ∈ C₁.wireSet ∨ q ∈ C₂.wireSet := by
  intro hq
  obtain ⟨g, hg, hqg⟩ := mem_wireSet_iff.mp hq
  rcases mem_zipLayers_flatten C₁.layers C₂.layers hg with h1 | h2
  · exact Or.inl (mem_wireSet_iff.mpr ⟨g, h1, hqg⟩)
  · exact Or.inr (mem_wireSet_iff.mpr ⟨g, h2, hqg⟩)

private def parallelListAux : (Cs : List (LayeredCircuit n)) →
    Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet) →
    { R : LayeredCircuit n // ∀ q ∈ R.wireSet, ∃ D ∈ Cs, q ∈ D.wireSet }
  | [], _ => ⟨empty n, by simp [empty, wireSet]⟩
  | C :: Cs, h =>
    let hcons := List.pairwise_cons.mp h
    let rest := parallelListAux Cs hcons.2
    ⟨parallel C rest.1 (by
        rw [Finset.disjoint_left]
        intro q hqC hqR
        obtain ⟨D, hD, hqD⟩ := rest.2 q hqR
        exact Finset.disjoint_left.mp (hcons.1 D hD) hqC hqD),
      fun q hq ↦ by
        rcases mem_wireSet_parallel_iff _ hq with hC | hR
        · exact ⟨C, List.mem_cons_self .., hC⟩
        · obtain ⟨D, hD, hqD⟩ := rest.2 q hR
          exact ⟨D, List.mem_cons_of_mem _ hD, hqD⟩⟩

/-- Parallel composition of a list of layered circuits acting on pairwise disjoint wire sets. -/
def parallelList (Cs : List (LayeredCircuit n))
    (hCs : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet)) : LayeredCircuit n :=
  (parallelListAux Cs hCs).1

theorem depth_parallelList (Cs : List (LayeredCircuit n))
    (hCs : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet)) (d : ℕ)
    (hd : ∀ C ∈ Cs, C.depth ≤ d) :
    (parallelList Cs hCs).depth ≤ d := by
  induction Cs with
  | nil => simp [parallelList, parallelListAux]
  | cons C Cs ih =>
    simp only [parallelList, parallelListAux, depth_parallel]
    exact max_le (hd C (List.mem_cons_self ..))
      (ih (List.pairwise_cons.mp hCs).2 fun C' hC' ↦ hd C' (List.mem_cons_of_mem _ hC'))

theorem tCount_parallelList (Cs : List (LayeredCircuit n))
    (hCs : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet)) :
    (parallelList Cs hCs).tCount = (Cs.map LayeredCircuit.tCount).sum := by
  induction Cs with
  | nil => simp [parallelList, parallelListAux]
  | cons C Cs ih =>
    simp only [parallelList, parallelListAux, tCount_parallel, List.map_cons, List.sum_cons]
    exact congrArg (C.tCount + ·) (ih (List.pairwise_cons.mp hCs).2)

theorem matrix_parallelList (Cs : List (LayeredCircuit n))
    (hCs : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet)) :
    (parallelList Cs hCs).matrix = Cs.foldr (fun C acc ↦ acc * C.matrix) 1 := by
  induction Cs with
  | nil => simp [parallelList, parallelListAux]
  | cons C Cs ih =>
    simp only [parallelList, parallelListAux, matrix_parallel, List.foldr_cons]
    exact congrArg (· * C.matrix) (ih (List.pairwise_cons.mp hCs).2)

/-- Sequential composition of a list of layered circuits. -/
def appendList : List (LayeredCircuit n) → LayeredCircuit n
  | [] => empty n
  | C :: Cs => C.append (appendList Cs)

@[simp] theorem appendList_nil : appendList ([] : List (LayeredCircuit n)) = empty n := by rfl
@[simp] theorem appendList_cons (C : LayeredCircuit n) (Cs : List (LayeredCircuit n)) :
    appendList (C :: Cs) = C.append (appendList Cs) := by rfl
theorem depth_appendList (Cs : List (LayeredCircuit n)) :
    (appendList Cs).depth = (Cs.map LayeredCircuit.depth).sum := by
  induction Cs with | nil => simp | cons C Cs ih => simp [ih]
theorem tCount_appendList (Cs : List (LayeredCircuit n)) :
    (appendList Cs).tCount = (Cs.map LayeredCircuit.tCount).sum := by
  induction Cs with | nil => simp | cons C Cs ih => simp [ih]
theorem tDepth_appendList (Cs : List (LayeredCircuit n)) :
    (appendList Cs).tDepth = (Cs.map LayeredCircuit.tDepth).sum := by
  induction Cs with | nil => simp | cons C Cs ih => simp [ih]
theorem cliffordDepth_appendList (Cs : List (LayeredCircuit n)) :
    (appendList Cs).cliffordDepth = (Cs.map LayeredCircuit.cliffordDepth).sum := by
  induction Cs with | nil => simp | cons C Cs ih => simp [ih]
theorem cnotCount_appendList (Cs : List (LayeredCircuit n)) :
    (appendList Cs).cnotCount = (Cs.map LayeredCircuit.cnotCount).sum := by
  induction Cs with | nil => simp | cons C Cs ih => simp [ih]
theorem mem_wireSet_appendList (Cs : List (LayeredCircuit n)) {q : Fin n} :
    q ∈ (appendList Cs).wireSet ↔ ∃ C ∈ Cs, q ∈ C.wireSet := by
  induction Cs with | nil => simp | cons C Cs ih => simp [ih]
theorem eval_appendList (Cs : List (LayeredCircuit n)) (ψ : Qubits n) :
    (appendList Cs).eval ψ = Cs.foldl (fun φ C ↦ C.eval φ) ψ := by
  induction Cs generalizing ψ with | nil => simp | cons C Cs ih => simp [ih]
theorem mem_wireSet_parallelList (Cs : List (LayeredCircuit n))
    (hCs : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet)) {q : Fin n}
    (hq : q ∈ (parallelList Cs hCs).wireSet) : ∃ C ∈ Cs, q ∈ C.wireSet :=
  (parallelListAux Cs hCs).2 q hq
theorem eval_parallelList (Cs : List (LayeredCircuit n))
    (hCs : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wireSet C₂.wireSet)) (ψ : Qubits n) :
    (parallelList Cs hCs).eval ψ = Cs.foldl (fun φ C ↦ C.eval φ) ψ := by
  induction Cs generalizing ψ with
  | nil => simp [parallelList, parallelListAux]
  | cons C Cs ih =>
    simpa [parallelList, parallelListAux, eval_parallel] using
      ih (List.pairwise_cons.mp hCs).2 (C.eval ψ)

/-- A circuit whose gates all lie in `S` leaves every qubit outside `S` untouched. -/
theorem eval_ket_unchanged_off {C : LayeredCircuit n} {S : Finset (Fin n)}
    (hS : C.wireSet ⊆ S) (x : Fin n → Bool) (y : Fin n → Bool)
    (hdiff : ∃ j, j ∉ S ∧ y j ≠ x j) :
    (C.eval (ket x)).ofLp y = 0 := by
  obtain ⟨j, hjS, hne⟩ := hdiff
  rw [eval, Circuit.eval_ket_apply]
  refine Circuit.matrix_eq_zero_of_ne ?_ hne
  intro pg hpg i hi
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpg
  have hjg : j ∈ g.wireSet := (CliffordTGate.mem_wireSet_iff_exists_wire g j).mpr ⟨i, hi⟩
  exact hjS (hS (mem_wireSet_iff.mpr ⟨g, hg, hjg⟩))

end LayeredCircuit

end Papers.arxiv_1812_00954
