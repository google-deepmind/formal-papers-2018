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

public import Papers.arxiv_1812_00954.SingleQubitSynth
public import Papers.arxiv_1812_00954.SwapNetwork
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Reversible Phase-Gradient Adders and Binary Angle Truncation

This module formalizes the ripple-carry modular adder `Add`, the signed controlled adder `Cadd_±`,
and binary angle truncation bounds from Appendix D.2 of Low, Kliuchnikov, and Schaeffer
(`arXiv:1812.00954`, `main.tex:689-755`).

## Main definitions

* `AddWires`, `addCircuit`: reversible `b`-bit ripple-carry modular adder using `8(b - 1)` T-gates
  (`main.tex:727`).
* `caddSignedCircuit`: signed controlled adder `CNOT_b(z; y) · Add · CNOT_b(z; y)` realizing
  `Add ⊗ |0⟩⟨0| + Add† ⊗ |1⟩⟨1|` with `8(b - 1)` T-gates (`main.tex:739`).
* `angleTruncation`: `b`-bit binary truncation `a_x ∈ [0, 2^b)` of `θ ∈ ℝ` (`main.tex:689`).

## Main results

* `addCircuit_eval_ket`, `addCircuit_fourier_eigenstate`: exact modular addition and Fourier
  eigenstate relation `Add |x⟩|ℱ_b⟩ = e^{2πi x / 2^b} |x⟩|ℱ_b⟩` (`main.tex:731`).
* `caddSignedCircuit_eval_fourier`: exact phase-gradient rotation
  `Cadd_± |x⟩|ℱ_b⟩|z⟩ = |x⟩|ℱ_b⟩ e^{2πi (x / 2^b) Z} |z⟩` (`main.tex:739`).
* `cadd_literal_eq_tensor_id`: formalization note on the `main.tex:735` typo
  (`Add ⊗ |0⟩⟨0| + Add ⊗ |1⟩⟨1| = Add ⊗ I`).
* `norm_exp_angleTruncation_sub_le`: `‖e^{i 2π θ} - e^{i 2π a / 2^b}‖ ≤ 2π / 2^b` (`main.tex:751`).
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex

/-! ### Reversible ripple-carry modular adder & signed `Cadd_±` (`main.tex:726-740`) -/

/-- Wire layout for an in-place `b`-bit modular adder `Add |x⟩|y⟩|0^b⟩ = |x⟩|(y + x) mod 2^b⟩|0^b⟩`
using `b` clean carry ancillas (`3b` qubits). -/
structure AddWires (m b : ℕ) where
  /-- Input addend register `x` (LSB first, preserved). -/
  xReg : Fin b → Fin m
  /-- Accumulator register `y` (LSB first, updated to `(y + x) mod 2^b`). -/
  yReg : Fin b → Fin m
  /-- Clean carry ancillas `c` initialized to `|0⟩` and restored to `|0⟩`. -/
  carry : Fin b → Fin m
  /-- `xReg` wires are distinct. -/
  injX : Function.Injective xReg
  /-- `yReg` wires are distinct. -/
  injY : Function.Injective yReg
  /-- `carry` wires are distinct. -/
  injC : Function.Injective carry
  /-- `xReg` and `yReg` are disjoint. -/
  disjXY : ∀ i j, xReg i ≠ yReg j
  /-- `xReg` and `carry` are disjoint. -/
  disjXC : ∀ i j, xReg i ≠ carry j
  /-- `yReg` and `carry` are disjoint. -/
  disjYC : ∀ i j, yReg i ≠ carry j

/-- Majority of three bits: `maj(a, b, c) = c ^^ ((a ^^ c) && (b ^^ c))`. -/
@[expose] def majBool (a b c : Bool) : Bool := c ^^ ((a ^^ c) && (b ^^ c))

/-- Carry-in bit at position `j` when adding `x` and `y`. -/
@[expose] def addCarry {b : ℕ} (x y : Fin b → Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => if h : j < b then majBool (x ⟨j, h⟩) (y ⟨j, h⟩) (addCarry x y j) else false

theorem bitsToNat_add_carry {b : ℕ} (x y : Fin b → Bool) :
    bitsToNat (fun j : Fin b ↦ x j ^^ y j ^^ addCarry x y j.1) =
      (bitsToNat x + bitsToNat y) % 2 ^ b := by
  have hind : ∀ r (hr : r ≤ b),
      (∑ j : Fin r, if x ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ ^^ y ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ ^^
          addCarry x y j.1 then 2 ^ j.1 else 0) +
        (if addCarry x y r then 2 ^ r else 0) =
      (∑ j : Fin r, if x ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ then 2 ^ j.1 else 0) +
      (∑ j : Fin r, if y ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ then 2 ^ j.1 else 0) := by
    intro r
    induction r with
    | zero => intro _; simp [addCarry]
    | succ r ih =>
      intro hr
      have hr' : r ≤ b := Nat.le_of_succ_le hr
      have hrl : r < b := hr
      have hprev := ih hr'
      have hcr : addCarry x y (r + 1) = majBool (x ⟨r, hr⟩) (y ⟨r, hr⟩) (addCarry x y r) := by
        simp [addCarry, hrl]
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rw [hcr]
      have hbit : (if x ⟨r, hr⟩ ^^ y ⟨r, hr⟩ ^^ addCarry x y r then 2 ^ r else 0) +
          (if majBool (x ⟨r, hr⟩) (y ⟨r, hr⟩) (addCarry x y r) then 2 ^ (r + 1) else 0) =
          (if x ⟨r, hr⟩ then 2 ^ r else 0) + (if y ⟨r, hr⟩ then 2 ^ r else 0) +
          (if addCarry x y r then 2 ^ r else 0) := by
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        rw [hpow]
        cases x ⟨r, hr⟩ <;> cases y ⟨r, hr⟩ <;> cases addCarry x y r <;>
          simp [majBool] <;> omega
      omega
  have hfull := hind b le_rfl
  have hlt : bitsToNat (fun j : Fin b ↦ x j ^^ y j ^^ addCarry x y j.1) < 2 ^ b :=
    bitsToNat_lt _
  have heq : bitsToNat (fun j : Fin b ↦ x j ^^ y j ^^ addCarry x y j.1) +
      (if addCarry x y b then 2 ^ b else 0) = bitsToNat x + bitsToNat y := by
    simpa [bitsToNat_eq_sum] using hfull
  cases hcb : addCarry x y b
  · simp only [hcb, Bool.false_eq_true, ↓reduceIte, add_zero] at heq
    rw [← heq, Nat.mod_eq_of_lt hlt]
  · simp only [hcb, ↓reduceIte] at heq
    rw [← heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- 4-T carry-step circuit on 4 wires `(x, y, c_in, c_out) = (0, 1, 2, 3)`:
computes `c_out ↦ c_out ^^ maj(x, y, c_in)` with zero phase error when `c_out = 0`, preserving
`x, y, c_in`. -/
def carryStepCircuit : LayeredCircuit 4 :=
  LayeredCircuit.appendList
    [LayeredCircuit.single (CliffordTGate.cnot 2 0 (by decide)),
     LayeredCircuit.single (CliffordTGate.cnot 2 1 (by decide)),
     margolusToffoliCircuit.mapWires (emb3 0 1 3 (by decide) (by decide) (by decide)),
     LayeredCircuit.single (CliffordTGate.cnot 2 3 (by decide)),
     LayeredCircuit.single (CliffordTGate.cnot 2 1 (by decide)),
     LayeredCircuit.single (CliffordTGate.cnot 2 0 (by decide))]

theorem carryStepCircuit_tCount : carryStepCircuit.tCount = 4 := by
  simp only [carryStepCircuit, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, LayeredCircuit.tCount_single, LayeredCircuit.tCount_mapWires,
    margolusToffoliCircuit_tCount, CliffordTGate.isT_cnot]; rfl

theorem carryStepCircuit_eval_ket (z : Fin 4 → Bool) (hz3 : z 3 = false) :
    carryStepCircuit.eval (ket z) = ket (Function.update z 3 (majBool (z 0) (z 1) (z 2))) := by
  let e : Fin 3 ↪ Fin 4 := emb3 0 1 3 (by decide) (by decide) (by decide)
  let z1 : Fin 4 → Bool :=
    Function.update (Function.update z 0 (z 0 ^^ z 2)) 1
      (Function.update z 0 (z 0 ^^ z 2) 1 ^^ Function.update z 0 (z 0 ^^ z 2) 2)
  have he0 : e 0 = 0 := by simp [e]
  have he1 : e 1 = 1 := by simp [e]
  have he2 : e 2 = 3 := by simp [e]
  simp only [carryStepCircuit, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil,
    LayeredCircuit.eval_single, CliffordTGate.eval_cnot_ket]
  rw [LayeredCircuit.eval_mapWires_ket_of_phased margolusToffoliCircuit_eval_ket]
  have h1 : (z1 ∘ e) 2 = false := by simp [z1, he2, Function.update, hz3]
  have h0 : (z1 ∘ e) 0 = (z 0 ^^ z 2) := by simp [z1, he0, Function.update]
  have h1' : (z1 ∘ e) 1 = (z 1 ^^ z 2) := by simp [z1, he1, Function.update]
  change (CliffordTGate.cnot 2 0 _).toPlacedGate.eval
      ((CliffordTGate.cnot 2 1 _).toPlacedGate.eval
        ((CliffordTGate.cnot 2 3 _).toPlacedGate.eval
          ((if (z1 ∘ e) 0 && !(z1 ∘ e) 1 && (z1 ∘ e) 2 then (-1 : ℂ) else 1) •
            ket (glue e (Function.update (z1 ∘ e) 2 ((z1 ∘ e) 2 ^^ ((z1 ∘ e) 0 && (z1 ∘ e) 1)))
              z1)))) = _
  simp only [h0, h1', h1, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_smul, Bool.false_xor,
    CliffordTGate.eval_cnot_ket]
  congr 1; funext i
  set u := Function.update (z1 ∘ e) 2 ((z 0 ^^ z 2) && (z 1 ^^ z 2))
  have hg2 : glue e u z1 2 = z 2 := by
    rw [agreeOff_glue e u z1 2 (fun t ↦ by fin_cases t <;> simp [he0, he1, he2])]
    simp [z1, Function.update]
  have hg3 : glue e u z1 3 = ((z 0 ^^ z 2) && (z 1 ^^ z 2)) := by
    have := congrFun (glue_comp e u z1) 2
    simpa [he2, u] using this
  have hg1 : glue e u z1 1 = (z 1 ^^ z 2) := by
    have := congrFun (glue_comp e u z1) 1
    rw [← h1']; simpa [he1, u] using this
  have hg0 : glue e u z1 0 = (z 0 ^^ z 2) := by
    have := congrFun (glue_comp e u z1) 0
    rw [← h0]; simpa [he0, u] using this
  fin_cases i
  · simp [Function.update, hg0, hg2]
  · simp [Function.update, hg1, hg2]
  · simp [Function.update, hg2]
  · simp [Function.update, hg3, hg2, majBool, Bool.xor_comm]

theorem carryStepCircuit_dagger_eval_ket (z : Fin 4 → Bool)
    (hz3 : z 3 = majBool (z 0) (z 1) (z 2)) :
    carryStepCircuit.dagger.eval (ket z) = ket (Function.update z 3 false) := by
  have hfwd := carryStepCircuit_eval_ket (Function.update z 3 false) (Function.update_self ..)
  have heq : Function.update (Function.update z 3 false) 3
      (majBool (Function.update z 3 false 0) (Function.update z 3 false 1)
        (Function.update z 3 false 2)) = z := by
    funext i; fin_cases i <;> simp [Function.update, hz3]
  rw [heq] at hfwd
  calc carryStepCircuit.dagger.eval (ket z)
      = carryStepCircuit.dagger.eval (carryStepCircuit.eval (ket (Function.update z 3 false))) := by
          rw [hfwd]
    _ = ket (Function.update z 3 false) := LayeredCircuit.eval_dagger_eval ..

/-- 4-wire embedding `(x_j, y_j, c_j, c_{j+1})` for stage `j < b - 1` of `addCircuit`. -/
private def AddWires.stepEmb {m b : ℕ} (W : AddWires m b) (j : ℕ) (hj : j + 1 < b) :
    Fin 4 ↪ Fin m :=
  ⟨fun t ↦ match t.1 with
    | 0 => W.xReg ⟨j, by omega⟩
    | 1 => W.yReg ⟨j, by omega⟩
    | 2 => W.carry ⟨j, by omega⟩
    | _ => W.carry ⟨j + 1, hj⟩,
   by
    intro a c h
    fin_cases a <;> fin_cases c
    all_goals try rfl
    all_goals dsimp only at h
    · exact (W.disjXY _ _ h).elim
    · exact (W.disjXC _ _ h).elim
    · exact (W.disjXC _ _ h).elim
    · exact (W.disjXY _ _ h.symm).elim
    · exact (W.disjYC _ _ h).elim
    · exact (W.disjYC _ _ h).elim
    · exact (W.disjXC _ _ h.symm).elim
    · exact (W.disjYC _ _ h.symm).elim
    · have := congrArg Fin.val (W.injC h); dsimp only at this; omega
    · exact (W.disjXC _ _ h.symm).elim
    · exact (W.disjYC _ _ h.symm).elim
    · have := congrArg Fin.val (W.injC h); dsimp only at this; omega⟩

/-- Forward carry sweep computing `c_0, ..., c_r` into clean ancillas (`4r` T-gates). -/
private def addCarrySweep {m b : ℕ} (W : AddWires m b) : (r : ℕ) → r < b → LayeredCircuit m
  | 0, _ => LayeredCircuit.empty m
  | r + 1, hr =>
      (addCarrySweep W r (by omega)).append (carryStepCircuit.mapWires (W.stepEmb r hr))

/-- Reverse carry uncomputation + sum-bit XOR sweep (`4r` T-gates). -/
private def addSumSweep {m b : ℕ} (W : AddWires m b) : (r : ℕ) → r < b → LayeredCircuit m
  | 0, hr =>
      (LayeredCircuit.single (CliffordTGate.cnot (W.xReg ⟨0, hr⟩) (W.yReg ⟨0, hr⟩)
        (W.disjXY _ _))).append
      (LayeredCircuit.single (CliffordTGate.cnot (W.carry ⟨0, hr⟩) (W.yReg ⟨0, hr⟩)
        (W.disjYC _ _).symm))
  | r + 1, hr =>
      LayeredCircuit.appendList
        [LayeredCircuit.single (CliffordTGate.cnot (W.xReg ⟨r + 1, hr⟩) (W.yReg ⟨r + 1, hr⟩)
           (W.disjXY _ _)),
         LayeredCircuit.single (CliffordTGate.cnot (W.carry ⟨r + 1, hr⟩) (W.yReg ⟨r + 1, hr⟩)
           (W.disjYC _ _).symm),
         carryStepCircuit.dagger.mapWires (W.stepEmb r hr),
         addSumSweep W r (by omega)]

/-- Reversible `b`-bit ripple-carry modular adder (`main.tex:727`):
`Add |x⟩|y⟩|0^b⟩ = |x⟩|(y + x) mod 2^b⟩|0^b⟩` with `8 * (b - 1)` T-gates and zero phase error. -/
def addCircuit {m b : ℕ} (W : AddWires m b) : LayeredCircuit m :=
  if h : 0 < b then
    (addCarrySweep W (b - 1) (by omega)).append (addSumSweep W (b - 1) (by omega))
  else LayeredCircuit.empty m

private theorem addCarrySweep_tCount {m b : ℕ} (W : AddWires m b) (r : ℕ) (hr : r < b) :
    (addCarrySweep W r hr).tCount = 4 * r := by
  induction r with
  | zero => simp [addCarrySweep]
  | succ r ih =>
    simp only [addCarrySweep, LayeredCircuit.tCount_append, LayeredCircuit.tCount_mapWires,
      carryStepCircuit_tCount, ih (by omega)]
    omega

private theorem addSumSweep_tCount {m b : ℕ} (W : AddWires m b) (r : ℕ) (hr : r < b) :
    (addSumSweep W r hr).tCount = 4 * r := by
  induction r with
  | zero =>
    simp [addSumSweep]
  | succ r ih =>
    simp only [addSumSweep, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, LayeredCircuit.tCount_single, LayeredCircuit.tCount_mapWires,
      LayeredCircuit.tCount_dagger, carryStepCircuit_tCount, ih (by omega),
      CliffordTGate.isT_cnot, Bool.false_eq_true, ↓reduceIte]
    omega

theorem addCircuit_tCount {m b : ℕ} (W : AddWires m b) :
    (addCircuit W).tCount = 8 * (b - 1) := by
  unfold addCircuit
  split_ifs with h
  · simp only [LayeredCircuit.tCount_append, addCarrySweep_tCount, addSumSweep_tCount]; omega
  · have hb : b = 0 := by omega
    subst hb; simp

theorem addCircuit_tCount_le {m b : ℕ} (W : AddWires m b) :
    (addCircuit W).tCount ≤ 8 * b := by
  rw [addCircuit_tCount]; omega

private theorem glue_stepEmb_update3 {m b : ℕ} (W : AddWires m b) (j : ℕ) (hj : j + 1 < b)
    (z : Fin m → Bool) (v : Bool) :
    glue (W.stepEmb j hj) (Function.update (z ∘ W.stepEmb j hj) 3 v) z =
      Function.update z (W.carry ⟨j + 1, hj⟩) v := by
  funext q
  have h0 : W.stepEmb j hj 0 = W.xReg ⟨j, by omega⟩ := rfl
  have h1 : W.stepEmb j hj 1 = W.yReg ⟨j, by omega⟩ := rfl
  have h2 : W.stepEmb j hj 2 = W.carry ⟨j, by omega⟩ := rfl
  have h3 : W.stepEmb j hj 3 = W.carry ⟨j + 1, hj⟩ := rfl
  by_cases hq3 : q = W.carry ⟨j + 1, hj⟩
  · subst hq3
    simpa [h3] using congrFun (glue_comp (W.stepEmb j hj)
      (Function.update (z ∘ W.stepEmb j hj) 3 v) z) 3
  · by_cases hq0 : q = W.xReg ⟨j, by omega⟩
    · subst hq0
      simpa [h0, Function.update_of_ne hq3] using congrFun (glue_comp (W.stepEmb j hj)
        (Function.update (z ∘ W.stepEmb j hj) 3 v) z) 0
    · by_cases hq1 : q = W.yReg ⟨j, by omega⟩
      · subst hq1
        simpa [h1, Function.update_of_ne hq3] using congrFun (glue_comp (W.stepEmb j hj)
          (Function.update (z ∘ W.stepEmb j hj) 3 v) z) 1
      · by_cases hq2 : q = W.carry ⟨j, by omega⟩
        · subst hq2
          simpa [h2, Function.update_of_ne hq3] using congrFun (glue_comp (W.stepEmb j hj)
            (Function.update (z ∘ W.stepEmb j hj) 3 v) z) 2
        · rw [agreeOff_glue (W.stepEmb j hj) _ z q fun t ↦ by
                fin_cases t
                · exact fun h ↦ hq0 (by simpa [h0] using h.symm)
                · exact fun h ↦ hq1 (by simpa [h1] using h.symm)
                · exact fun h ↦ hq2 (by simpa [h2] using h.symm)
                · exact fun h ↦ hq3 (by simpa [h3] using h.symm),
              Function.update_of_ne hq3]

/-- Exact computational-basis semantics of `addCircuit` (`main.tex:727`): updates `W.yReg` to the
`b`-bit binary representation of `(bitsToNat (x ∘ W.yReg) + bitsToNat (x ∘ W.xReg)) % 2^b`,
restoring all clean carries `W.carry` to `0` and leaving `W.xReg` and external wires untouched. -/
theorem addCircuit_eval_ket {m b : ℕ} (W : AddWires m b) (x : Fin m → Bool)
    (hc : ∀ j : Fin b, x (W.carry j) = false) :
    (addCircuit W).eval (ket x) =
      ket (fun q ↦
        if h : ∃ j : Fin b, W.yReg j = q then
          x (W.xReg h.choose) ^^ x (W.yReg h.choose) ^^
            addCarry (fun i ↦ x (W.xReg i)) (fun i ↦ x (W.yReg i)) h.choose.1
        else x q) := by
  let xv : Fin b → Bool := fun i ↦ x (W.xReg i)
  let yv : Fin b → Bool := fun i ↦ x (W.yReg i)
  unfold addCircuit
  split_ifs with hb
  · have hcarry : ∀ r (hr : r < b),
        (addCarrySweep W r hr).eval (ket x) =
          ket (fun q ↦
            if h : ∃ j : Fin b, j.1 ≤ r ∧ W.carry j = q then addCarry xv yv h.choose.1
            else x q) := by
      intro r
      induction r with
      | zero =>
        intro hr
        simp only [addCarrySweep, LayeredCircuit.eval_empty]
        congr 1; funext q
        split_ifs with h
        · have hj0 : h.choose.1 = 0 := Nat.eq_zero_of_le_zero h.choose_spec.1
          rw [hj0, addCarry, ← h.choose_spec.2, hc]
        · rfl
      | succ r ih =>
        intro hr
        simp only [addCarrySweep, LayeredCircuit.eval_append]
        rw [ih (by omega)]
        set z : Fin m → Bool := fun q ↦
          if h : ∃ j : Fin b, j.1 ≤ r ∧ W.carry j = q then addCarry xv yv h.choose.1 else x q
        have hz3 : (z ∘ W.stepEmb r hr) 3 = false := by
          have hn : ¬∃ j : Fin b, j.1 ≤ r ∧ W.carry j = W.carry ⟨r + 1, hr⟩ := by
            rintro ⟨j, hj, heq⟩; have := congrArg Fin.val (W.injC heq); dsimp only at this; omega
          simp only [Function.comp_apply, z, show W.stepEmb r hr 3 = W.carry ⟨r + 1, hr⟩ from rfl,
            hn, ↓reduceDIte, hc]
        have hev_step : (carryStepCircuit.mapWires (W.stepEmb r hr)).eval (ket z) =
            ket (Function.update z (W.carry ⟨r + 1, hr⟩) (addCarry xv yv (r + 1))) := by
          have hlift : (carryStepCircuit.mapWires (W.stepEmb r hr)).eval (ket z) =
              ket (glue (W.stepEmb r hr)
                (Function.update (z ∘ W.stepEmb r hr) 3
                  (majBool ((z ∘ W.stepEmb r hr) 0) ((z ∘ W.stepEmb r hr) 1)
                    ((z ∘ W.stepEmb r hr) 2))) z) := by
            -- `carryStepCircuit_eval_ket` on `z ∘ e` lifts via `LayeredCircuit.matrix_mapWires`.
            ext y
            rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires,
              ← LayeredCircuit.eval_ket_apply, carryStepCircuit_eval_ket _ hz3,
              ket_apply, ket_apply]
            have hiff : (AgreeOff (W.stepEmb r hr) y z ∧
                y ∘ W.stepEmb r hr = Function.update (z ∘ W.stepEmb r hr) 3
                  (majBool ((z ∘ W.stepEmb r hr) 0) ((z ∘ W.stepEmb r hr) 1)
                    ((z ∘ W.stepEmb r hr) 2))) ↔
                y = glue (W.stepEmb r hr) (Function.update (z ∘ W.stepEmb r hr) 3
                  (majBool ((z ∘ W.stepEmb r hr) 0) ((z ∘ W.stepEmb r hr) 1)
                    ((z ∘ W.stepEmb r hr) 2))) z := by
              constructor
              · rintro ⟨hoff, hon⟩; funext q
                by_cases hq : ∃ i, W.stepEmb r hr i = q
                · obtain ⟨i, rfl⟩ := hq
                  change (y ∘ W.stepEmb r hr) i = (glue (W.stepEmb r hr) _ z ∘ W.stepEmb r hr) i
                  rw [glue_comp, hon]
                · rw [agreeOff_glue (W.stepEmb r hr) _ z q (fun i h ↦ hq ⟨i, h⟩)]
                  exact hoff q fun i h ↦ hq ⟨i, h⟩
              · rintro rfl
                exact ⟨fun q hq ↦ agreeOff_glue (W.stepEmb r hr) _ z q hq,
                  glue_comp (W.stepEmb r hr) _ z⟩
            by_cases hC : y = glue (W.stepEmb r hr) (Function.update (z ∘ W.stepEmb r hr) 3
                (majBool ((z ∘ W.stepEmb r hr) 0) ((z ∘ W.stepEmb r hr) 1)
                  ((z ∘ W.stepEmb r hr) 2))) z
            · obtain ⟨hA, hB⟩ := hiff.mpr hC
              rw [ite_eq_left_of_eq_true _ _ (eq_true hC),
                ite_eq_left_of_eq_true _ _ (eq_true hA),
                ite_eq_left_of_eq_true _ _ (eq_true hB)]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hC)]
              by_cases hA : AgreeOff (W.stepEmb r hr) y z
              · have hB : ¬(y ∘ W.stepEmb r hr = Function.update (z ∘ W.stepEmb r hr) 3
                    (majBool ((z ∘ W.stepEmb r hr) 0) ((z ∘ W.stepEmb r hr) 1)
                      ((z ∘ W.stepEmb r hr) 2))) := fun hB ↦ hC (hiff.mp ⟨hA, hB⟩)
                rw [ite_eq_left_of_eq_true _ _ (eq_true hA),
                  ite_eq_right_of_eq_false _ _ (eq_false hB)]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hA)]
          rw [hlift, glue_stepEmb_update3]
          congr 2
          have hz0 : (z ∘ W.stepEmb r hr) 0 = xv ⟨r, by omega⟩ := by
            have hn : ¬∃ j : Fin b, j.1 ≤ r ∧ W.carry j = W.xReg ⟨r, by omega⟩ :=
              fun ⟨j, _, h⟩ ↦ W.disjXC _ j h.symm
            simp [z, show W.stepEmb r hr 0 = W.xReg ⟨r, by omega⟩ from rfl, hn, xv]
          have hz1 : (z ∘ W.stepEmb r hr) 1 = yv ⟨r, by omega⟩ := by
            have hn : ¬∃ j : Fin b, j.1 ≤ r ∧ W.carry j = W.yReg ⟨r, by omega⟩ :=
              fun ⟨j, _, h⟩ ↦ W.disjYC _ j h.symm
            simp [z, show W.stepEmb r hr 1 = W.yReg ⟨r, by omega⟩ from rfl, hn, yv]
          have hz2 : (z ∘ W.stepEmb r hr) 2 = addCarry xv yv r := by
            have hex : ∃ j : Fin b, j.1 ≤ r ∧ W.carry j = W.carry ⟨r, by omega⟩ :=
              ⟨⟨r, by omega⟩, le_rfl, rfl⟩
            have hch : hex.choose = ⟨r, by omega⟩ := W.injC hex.choose_spec.2
            simp [z, show W.stepEmb r hr 2 = W.carry ⟨r, by omega⟩ from rfl, hex, hch]
          rw [hz0, hz1, hz2, addCarry]
          simp [show r < b by omega]
        rw [hev_step]
        congr 1; funext q
        by_cases hqr : q = W.carry ⟨r + 1, hr⟩
        · subst hqr
          have hex : ∃ j : Fin b, j.1 ≤ r + 1 ∧ W.carry j = W.carry ⟨r + 1, hr⟩ :=
            ⟨⟨r + 1, hr⟩, le_rfl, rfl⟩
          have hch : hex.choose = ⟨r + 1, hr⟩ := W.injC hex.choose_spec.2
          simp [Function.update_self, hex, hch]
        · rw [Function.update_of_ne hqr]
          by_cases h1 : ∃ j : Fin b, j.1 ≤ r ∧ W.carry j = q
          · have h2 : ∃ j : Fin b, j.1 ≤ r + 1 ∧ W.carry j = q :=
              ⟨h1.choose, Nat.le_succ_of_le h1.choose_spec.1, h1.choose_spec.2⟩
            have hch : h1.choose = h2.choose :=
              W.injC (h1.choose_spec.2.trans h2.choose_spec.2.symm)
            simp [z, h1, h2, hch]
          · have h2 : ¬∃ j : Fin b, j.1 ≤ r + 1 ∧ W.carry j = q := by
              rintro ⟨j, hj, hjeq⟩
              rcases Nat.eq_or_lt_of_le hj with hje | hjl
              · exact hqr (hjeq.symm.trans (congrArg W.carry (Fin.ext hje)))
              · exact h1 ⟨j, Nat.lt_succ_iff.mp hjl, hjeq⟩
            simp [z, h1, h2]
    have hsum : ∀ r (hr : r < b) (w : Fin m → Bool),
        (∀ j : Fin b, j.1 ≤ r → w (W.xReg j) = xv j) →
        (∀ j : Fin b, j.1 ≤ r → w (W.yReg j) = yv j) →
        (∀ j : Fin b, j.1 ≤ r → w (W.carry j) = addCarry xv yv j.1) →
        (addSumSweep W r hr).eval (ket w) =
          ket (fun q ↦
            if h : ∃ j : Fin b, j.1 ≤ r ∧ W.yReg j = q then
              xv h.choose ^^ yv h.choose ^^ addCarry xv yv h.choose.1
            else if ∃ j : Fin b, j.1 ≤ r ∧ W.carry j = q then false
            else w q) := by
      intro r
      induction r with
      | zero =>
        intro hr w hwx hwy hwc
        simp only [addSumSweep, LayeredCircuit.eval_append, LayeredCircuit.eval_single,
          CliffordTGate.eval_cnot_ket]
        congr 1; funext q
        by_cases hqy : q = W.yReg ⟨0, hr⟩
        · subst hqy
          have hex : ∃ j : Fin b, j.1 ≤ 0 ∧ W.yReg j = W.yReg ⟨0, hr⟩ := ⟨⟨0, hr⟩, le_rfl, rfl⟩
          have hch : hex.choose = ⟨0, hr⟩ := W.injY hex.choose_spec.2
          simp only [Function.update_self, Function.update_of_ne (W.disjYC _ _).symm,
            hwx ⟨0, hr⟩ le_rfl, hwy ⟨0, hr⟩ le_rfl, hwc ⟨0, hr⟩ le_rfl, hex, ↓reduceDIte, hch]
          cases xv ⟨0, hr⟩ <;> cases yv ⟨0, hr⟩ <;> cases addCarry xv yv 0 <;> rfl
        · have hny : ¬∃ j : Fin b, j.1 ≤ 0 ∧ W.yReg j = q := by
            rintro ⟨j, hj, rfl⟩; exact hqy (congrArg W.yReg (Fin.ext (Nat.eq_zero_of_le_zero hj)))
          rw [Function.update_of_ne hqy, Function.update_of_ne hqy]
          simp only [hny, ↓reduceDIte]
          split_ifs with hqc
          · obtain ⟨j, hj, rfl⟩ := hqc
            rw [hwc j hj, Nat.eq_zero_of_le_zero hj]; rfl
          · rfl
      | succ r ih =>
        intro hr w hwx hwy hwc
        simp only [addSumSweep, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil,
          LayeredCircuit.eval_single, CliffordTGate.eval_cnot_ket]
        set w₁ : Fin m → Bool := Function.update (Function.update w (W.yReg ⟨r + 1, hr⟩)
            (w (W.yReg ⟨r + 1, hr⟩) ^^ w (W.xReg ⟨r + 1, hr⟩))) (W.yReg ⟨r + 1, hr⟩)
            (Function.update w (W.yReg ⟨r + 1, hr⟩)
              (w (W.yReg ⟨r + 1, hr⟩) ^^ w (W.xReg ⟨r + 1, hr⟩)) (W.yReg ⟨r + 1, hr⟩) ^^
             Function.update w (W.yReg ⟨r + 1, hr⟩)
              (w (W.yReg ⟨r + 1, hr⟩) ^^ w (W.xReg ⟨r + 1, hr⟩)) (W.carry ⟨r + 1, hr⟩))
        have hw₁_e : (w₁ ∘ W.stepEmb r hr) 3 =
            majBool ((w₁ ∘ W.stepEmb r hr) 0) ((w₁ ∘ W.stepEmb r hr) 1) ((w₁ ∘ W.stepEmb r hr) 2)
              := by
          have h0 : (w₁ ∘ W.stepEmb r hr) 0 = xv ⟨r, by omega⟩ := by
            simp [w₁, show W.stepEmb r hr 0 = W.xReg ⟨r, by omega⟩ from rfl,
              Function.update_of_ne (W.disjXY _ _), hwx ⟨r, by omega⟩ (by dsimp only; omega)]
          have h1 : (w₁ ∘ W.stepEmb r hr) 1 = yv ⟨r, by omega⟩ := by
            have hne : W.yReg ⟨r, by omega⟩ ≠ W.yReg ⟨r + 1, hr⟩ := fun h ↦ by
              have := congrArg Fin.val (W.injY h); dsimp only at this; omega
            simp [w₁, show W.stepEmb r hr 1 = W.yReg ⟨r, by omega⟩ from rfl,
              Function.update_of_ne hne, hwy ⟨r, by omega⟩ (by dsimp only; omega)]
          have h2 : (w₁ ∘ W.stepEmb r hr) 2 = addCarry xv yv r := by
            simp [w₁, show W.stepEmb r hr 2 = W.carry ⟨r, by omega⟩ from rfl,
              Function.update_of_ne (W.disjYC _ _).symm, hwc ⟨r, by omega⟩ (by dsimp only; omega)]
          have h3 : (w₁ ∘ W.stepEmb r hr) 3 = addCarry xv yv (r + 1) := by
            simp [w₁, show W.stepEmb r hr 3 = W.carry ⟨r + 1, hr⟩ from rfl,
              Function.update_of_ne (W.disjYC _ _).symm, hwc ⟨r + 1, hr⟩ le_rfl]
          rw [h0, h1, h2, h3, addCarry]; simp [show r < b by omega]
        have hdag_step : (carryStepCircuit.dagger.mapWires (W.stepEmb r hr)).eval (ket w₁) =
            ket (Function.update w₁ (W.carry ⟨r + 1, hr⟩) false) := by
          have hlift : (carryStepCircuit.dagger.mapWires (W.stepEmb r hr)).eval (ket w₁) =
              ket (glue (W.stepEmb r hr) (Function.update (w₁ ∘ W.stepEmb r hr) 3 false) w₁) := by
            ext y
            rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires,
              ← LayeredCircuit.eval_ket_apply, carryStepCircuit_dagger_eval_ket _ hw₁_e,
              ket_apply, ket_apply]
            have hiff : (AgreeOff (W.stepEmb r hr) y w₁ ∧
                y ∘ W.stepEmb r hr = Function.update (w₁ ∘ W.stepEmb r hr) 3 false) ↔
                y = glue (W.stepEmb r hr) (Function.update (w₁ ∘ W.stepEmb r hr) 3 false) w₁ := by
              constructor
              · rintro ⟨hoff, hon⟩; funext q
                by_cases hq : ∃ i, W.stepEmb r hr i = q
                · obtain ⟨i, rfl⟩ := hq
                  change (y ∘ W.stepEmb r hr) i = (glue (W.stepEmb r hr) _ w₁ ∘ W.stepEmb r hr) i
                  rw [glue_comp, hon]
                · rw [agreeOff_glue (W.stepEmb r hr) _ w₁ q (fun i h ↦ hq ⟨i, h⟩)]
                  exact hoff q fun i h ↦ hq ⟨i, h⟩
              · rintro rfl
                exact ⟨fun q hq ↦ agreeOff_glue (W.stepEmb r hr) _ w₁ q hq,
                  glue_comp (W.stepEmb r hr) _ w₁⟩
            by_cases hC : y = glue (W.stepEmb r hr) (Function.update (w₁ ∘ W.stepEmb r hr) 3 false)
                w₁
            · obtain ⟨hA, hB⟩ := hiff.mpr hC
              rw [ite_eq_left_of_eq_true _ _ (eq_true hC),
                ite_eq_left_of_eq_true _ _ (eq_true hA),
                ite_eq_left_of_eq_true _ _ (eq_true hB)]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hC)]
              by_cases hA : AgreeOff (W.stepEmb r hr) y w₁
              · have hB : ¬(y ∘ W.stepEmb r hr =
                    Function.update (w₁ ∘ W.stepEmb r hr) 3 false) :=
                  fun hB ↦ hC (hiff.mp ⟨hA, hB⟩)
                rw [ite_eq_left_of_eq_true _ _ (eq_true hA),
                  ite_eq_right_of_eq_false _ _ (eq_false hB)]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hA)]
          rw [hlift, glue_stepEmb_update3]
        rw [hdag_step]
        set w₂ : Fin m → Bool := Function.update w₁ (W.carry ⟨r + 1, hr⟩) false
        rw [ih (by omega) w₂
          (fun j hj ↦ by
            simp [w₂, w₁, Function.update_of_ne (W.disjXC _ _),
              Function.update_of_ne (W.disjXY _ _), hwx j (Nat.le_succ_of_le hj)])
          (fun j hj ↦ by
            have hne : W.yReg j ≠ W.yReg ⟨r + 1, hr⟩ := fun h ↦ by
              have := congrArg Fin.val (W.injY h); dsimp only at this; omega
            simp [w₂, w₁, Function.update_of_ne (W.disjYC _ _), Function.update_of_ne hne,
              hwy j (Nat.le_succ_of_le hj)])
          (fun j hj ↦ by
            have hne : W.carry j ≠ W.carry ⟨r + 1, hr⟩ := fun h ↦ by
              have := congrArg Fin.val (W.injC h); dsimp only at this; omega
            simp [w₂, w₁, Function.update_of_ne hne, Function.update_of_ne (W.disjYC _ _).symm,
              hwc j (Nat.le_succ_of_le hj)])]
        congr 1; funext q
        by_cases hqy : q = W.yReg ⟨r + 1, hr⟩
        · subst hqy
          have hn1 : ¬∃ j : Fin b, j.1 ≤ r ∧ W.yReg j = W.yReg ⟨r + 1, hr⟩ := by
            rintro ⟨j, hj, h⟩; have := congrArg Fin.val (W.injY h); dsimp only at this; omega
          have hnc : ¬∃ j : Fin b, j.1 ≤ r ∧ W.carry j = W.yReg ⟨r + 1, hr⟩ :=
            fun ⟨j, _, h⟩ ↦ W.disjYC _ j h.symm
          have hex : ∃ j : Fin b, j.1 ≤ r + 1 ∧ W.yReg j = W.yReg ⟨r + 1, hr⟩ :=
            ⟨⟨r + 1, hr⟩, le_rfl, rfl⟩
          have hch : hex.choose = ⟨r + 1, hr⟩ := W.injY hex.choose_spec.2
          simp only [hn1, hnc, ↓reduceDIte, ↓reduceIte, hex, hch, w₂, w₁,
            Function.update_of_ne (W.disjYC _ _), Function.update_self,
            Function.update_of_ne (W.disjYC _ _).symm, hwx ⟨r + 1, hr⟩ le_rfl,
            hwy ⟨r + 1, hr⟩ le_rfl, hwc ⟨r + 1, hr⟩ le_rfl]
          cases xv ⟨r + 1, hr⟩ <;> cases yv ⟨r + 1, hr⟩ <;> cases addCarry xv yv (r + 1) <;> rfl
        · by_cases hqc : q = W.carry ⟨r + 1, hr⟩
          · subst hqc
            have hny1 : ¬∃ j : Fin b, j.1 ≤ r ∧ W.yReg j = W.carry ⟨r + 1, hr⟩ :=
              fun ⟨j, _, h⟩ ↦ W.disjYC j _ h
            have hny2 : ¬∃ j : Fin b, j.1 ≤ r + 1 ∧ W.yReg j = W.carry ⟨r + 1, hr⟩ :=
              fun ⟨j, _, h⟩ ↦ W.disjYC j _ h
            have hnc1 : ¬∃ j : Fin b, j.1 ≤ r ∧ W.carry j = W.carry ⟨r + 1, hr⟩ := by
              rintro ⟨j, hj, h⟩; have := congrArg Fin.val (W.injC h); dsimp only at this; omega
            have hnc2 : ∃ j : Fin b, j.1 ≤ r + 1 ∧ W.carry j = W.carry ⟨r + 1, hr⟩ :=
              ⟨⟨r + 1, hr⟩, le_rfl, rfl⟩
            simp [hny1, hny2, hnc1, hnc2, w₂]
          · by_cases hyr : ∃ j : Fin b, j.1 ≤ r ∧ W.yReg j = q
            · have hyr' : ∃ j : Fin b, j.1 ≤ r + 1 ∧ W.yReg j = q :=
                ⟨hyr.choose, Nat.le_succ_of_le hyr.choose_spec.1, hyr.choose_spec.2⟩
              have hch : hyr.choose = hyr'.choose :=
                W.injY (hyr.choose_spec.2.trans hyr'.choose_spec.2.symm)
              simp [hyr, hyr', hch]
            · have hyr' : ¬∃ j : Fin b, j.1 ≤ r + 1 ∧ W.yReg j = q := by
                rintro ⟨j, hj, rfl⟩
                rcases Nat.eq_or_lt_of_le hj with hje | hjl
                · exact hqy (congrArg W.yReg (Fin.ext hje))
                · exact hyr ⟨j, Nat.lt_succ_iff.mp hjl, rfl⟩
              by_cases hcr : ∃ j : Fin b, j.1 ≤ r ∧ W.carry j = q
              · have hcr' : ∃ j : Fin b, j.1 ≤ r + 1 ∧ W.carry j = q :=
                  ⟨hcr.choose, Nat.le_succ_of_le hcr.choose_spec.1, hcr.choose_spec.2⟩
                simp [hyr, hyr', hcr, hcr']
              · have hcr' : ¬∃ j : Fin b, j.1 ≤ r + 1 ∧ W.carry j = q := by
                  rintro ⟨j, hj, rfl⟩
                  rcases Nat.eq_or_lt_of_le hj with hje | hjl
                  · exact hqc (congrArg W.carry (Fin.ext hje))
                  · exact hcr ⟨j, Nat.lt_succ_iff.mp hjl, rfl⟩
                simp [hyr, hyr', hcr, hcr', w₂, w₁, Function.update_of_ne hqc,
                  Function.update_of_ne hqy]
    rw [LayeredCircuit.eval_append, hcarry (b - 1) (by omega)]
    rw [hsum (b - 1) (by omega) _
      (fun j _ ↦ by
        have hn : ¬∃ i : Fin b, i.1 ≤ b - 1 ∧ W.carry i = W.xReg j :=
          fun ⟨i, _, h⟩ ↦ W.disjXC j i h.symm
        simp [hn, xv])
      (fun j _ ↦ by
        have hn : ¬∃ i : Fin b, i.1 ≤ b - 1 ∧ W.carry i = W.yReg j :=
          fun ⟨i, _, h⟩ ↦ W.disjYC j i h.symm
        simp [hn, yv])
      (fun j _ ↦ by
        have hex : ∃ i : Fin b, i.1 ≤ b - 1 ∧ W.carry i = W.carry j := ⟨j, by omega, rfl⟩
        have hch : hex.choose = j := W.injC hex.choose_spec.2
        simp [hex, hch])]
    congr 1; funext q
    by_cases hqy : ∃ j : Fin b, W.yReg j = q
    · have hqy' : ∃ j : Fin b, j.1 ≤ b - 1 ∧ W.yReg j = q := ⟨hqy.choose, by omega, hqy.choose_spec⟩
      have hch : hqy'.choose = hqy.choose :=
        W.injY (hqy'.choose_spec.2.trans hqy.choose_spec.symm)
      simp [hqy, hqy', hch, xv, yv]
    · have hqy' : ¬∃ j : Fin b, j.1 ≤ b - 1 ∧ W.yReg j = q := fun ⟨j, _, h⟩ ↦ hqy ⟨j, h⟩
      by_cases hqc : ∃ j : Fin b, j.1 ≤ b - 1 ∧ W.carry j = q
      · obtain ⟨j, _, rfl⟩ := hqc
        simp [hqy, hqy', show ∃ i : Fin b, i.1 ≤ b - 1 ∧
          W.carry i = W.carry j from ⟨j, by omega, rfl⟩,
          hc j]
      · simp [hqy, hqy', hqc]
  · have hb0 : b = 0 := by omega
    subst hb0
    simp only [LayeredCircuit.eval_empty]
    refine congrArg ket (funext fun q ↦ ?_)
    simp

/-- **Fourier eigenstate theorem (`main.tex:731`)**: on any basis state `|x⟩` for `W.xReg`
and Fourier state `|ℱ_b⟩` on `W.yReg` (with clean carries `0`), `addCircuit` multiplies by the
exact phase `e^{2πi · bitsToNat(x ∘ W.xReg) / 2^b}`. -/
theorem addCircuit_fourier_eigenstate {m b : ℕ} (W : AddWires m b) (base : Fin m → Bool)
    (hc : ∀ j : Fin b, base (W.carry j) = false) :
    let initState : Qubits m :=
      ∑ y : Fin b → Bool, (fourierState b).ofLp y •
        ket (fun q ↦ if h : ∃ j : Fin b, W.yReg j = q then y h.choose else base q)
    (addCircuit W).eval initState =
      Complex.exp (2 * (π : ℂ) * Complex.I * (bitsToNat (fun j ↦ base (W.xReg j)) : ℂ) /
        (2 ^ b : ℂ)) • initState := by
  intro initState
  let xv : Fin b → Bool := fun j ↦ base (W.xReg j)
  let embState (y : Fin b → Bool) : Fin m → Bool :=
    fun q ↦ if h : ∃ j : Fin b, W.yReg j = q then y h.choose else base q
  have htb : ∀ k (w : Fin k → Bool) (i : Fin k), Nat.testBit (bitsToNat w) i.1 = w i := by
    intro k
    induction k with
    | zero => intro _ i; exact Fin.elim0 i
    | succ k ih =>
      intro w i
      rw [bitsToNat_eq_sum, Fin.sum_univ_succ]
      have hrest : (∑ t : Fin k, if w t.succ then 2 ^ (t.succ : ℕ) else 0) =
          2 * bitsToNat (fun t : Fin k ↦ w t.succ) := by
        rw [bitsToNat_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [Fin.val_succ, pow_succ']; split_ifs <;> ring
      rw [hrest]
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
        cases w 0 <;> simp
      · intro t
        simp only [Fin.val_succ, Fin.val_zero, pow_zero, Nat.testBit_succ]
        have hdiv : ((if w 0 then 1 else 0) + 2 * bitsToNat (fun s : Fin k ↦ w s.succ)) / 2 =
            bitsToNat (fun s : Fin k ↦ w s.succ) := by
          cases w 0 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
        rw [hdiv]; exact ih (fun s ↦ w s.succ) t
  have hbits : ∀ (k n : ℕ), n < 2 ^ k → bitsToNat (fun j : Fin k ↦ Nat.testBit n j.1) = n := by
    intro k
    induction k with
    | zero => intro n hn; simp at hn; simp [bitsToNat_eq_sum, hn]
    | succ k ih =>
      intro n hn
      rw [bitsToNat_eq_sum, Fin.sum_univ_succ]
      have hrest : (∑ t : Fin k, if Nat.testBit n (t.succ : ℕ) then 2 ^ (t.succ : ℕ) else 0) =
          2 * bitsToNat (fun t : Fin k ↦ Nat.testBit (n / 2) t.1) := by
        rw [bitsToNat_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [Fin.val_succ, Nat.testBit_succ, pow_succ']; split_ifs <;> ring
      rw [hrest, ih (n / 2) (by have := pow_succ' 2 k; omega)]
      simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
      have hmod := Nat.div_add_mod n 2
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega
  let addPerm : (Fin b → Bool) ≃ (Fin b → Bool) :=
    ⟨fun y j ↦ xv j ^^ y j ^^ addCarry xv y j.1,
     fun z j ↦ (Nat.testBit ((bitsToNat z + (2 ^ b - bitsToNat xv)) % 2 ^ b) j.1),
     by
      intro y; funext j; dsimp only
      have h1 := bitsToNat_add_carry xv y
      have hmod : ((bitsToNat xv + bitsToNat y) % 2 ^ b + (2 ^ b - bitsToNat xv)) % 2 ^ b =
          bitsToNat y := by
        have hlt1 := bitsToNat_lt xv; have hlt2 := bitsToNat_lt y
        rw [Nat.mod_add_mod]
        have hsum : bitsToNat xv + bitsToNat y + (2 ^ b - bitsToNat xv) = bitsToNat y + 2 ^ b := by
          omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [h1, hmod, htb b y j],
     by
      intro z; funext j; dsimp only
      let y' : Fin b → Bool :=
        fun j ↦ Nat.testBit ((bitsToNat z + (2 ^ b - bitsToNat xv)) % 2 ^ b) j.1
      change (xv j ^^ y' j ^^ addCarry xv y' j.1) = z j
      rw [← htb b (fun i ↦ xv i ^^ y' i ^^ addCarry xv y' i.1) j, bitsToNat_add_carry]
      have h1 : bitsToNat y' = (bitsToNat z + (2 ^ b - bitsToNat xv)) % 2 ^ b :=
        hbits b ((bitsToNat z + (2 ^ b - bitsToNat xv)) % 2 ^ b) (Nat.mod_lt _ (by positivity))
      rw [h1]
      have hlt1 := bitsToNat_lt xv; have hlt2 := bitsToNat_lt z
      have hmod : (bitsToNat xv + (bitsToNat z + (2 ^ b - bitsToNat xv)) % 2 ^ b) % 2 ^ b =
          bitsToNat z := by
        rw [Nat.add_mod_mod]
        have hsum : bitsToNat xv + (bitsToNat z + (2 ^ b - bitsToNat xv)) =
          bitsToNat z + 2 ^ b := by
          omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod, htb b z j]⟩
  simp only [initState, map_sum, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp addPerm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, addCircuit_eval_ket W (embState y) (fun j ↦ by
    have hn : ¬∃ i : Fin b, W.yReg i = W.carry j := fun ⟨i, h⟩ ↦ W.disjYC i j h
    simp [embState, hn, hc j])]
  have hstate : (fun q ↦ if h : ∃ j : Fin b, W.yReg j = q then
      embState y (W.xReg h.choose) ^^ embState y (W.yReg h.choose) ^^
        addCarry (fun i ↦ embState y (W.xReg i)) (fun i ↦ embState y (W.yReg i)) h.choose.1
      else embState y q) = embState (addPerm y) := by
    funext q
    have hx_eq : ∀ i, embState y (W.xReg i) = xv i := fun i ↦ by
      have hn : ¬∃ j : Fin b, W.yReg j = W.xReg i := fun ⟨j, h⟩ ↦ W.disjXY i j h.symm
      simp [embState, hn, xv]
    have hy_eq : ∀ i, embState y (W.yReg i) = y i := fun i ↦ by
      have hex : ∃ j : Fin b, W.yReg j = W.yReg i := ⟨i, rfl⟩
      have hch : hex.choose = i := W.injY hex.choose_spec
      simp [embState, hex, hch]
    by_cases hq : ∃ j : Fin b, W.yReg j = q
    · simp only [hq, ↓reduceDIte, embState, hx_eq, hy_eq]; rfl
    · simp only [hq, ↓reduceDIte, embState]
  rw [hstate, smul_smul]
  congr 1
  simp only [fourierState_apply]
  have hbits : bitsToNat (addPerm y) = (bitsToNat xv + bitsToNat y) % 2 ^ b :=
    bitsToNat_add_carry xv y
  rw [hbits]
  have hlt1 := bitsToNat_lt xv; have hlt2 := bitsToNat_lt y
  have hmod_cases : (bitsToNat xv + bitsToNat y) % 2 ^ b = bitsToNat xv + bitsToNat y ∨
      (bitsToNat xv + bitsToNat y) % 2 ^ b + 2 ^ b = bitsToNat xv + bitsToNat y := by
    by_cases hlt : bitsToNat xv + bitsToNat y < 2 ^ b
    · left; exact Nat.mod_eq_of_lt hlt
    · right
      have hlt2b : bitsToNat xv + bitsToNat y - 2 ^ b < 2 ^ b := by omega
      have h1 : bitsToNat xv + bitsToNat y = (bitsToNat xv + bitsToNat y - 2 ^ b) + 2 ^ b := by
        omega
      conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2b]
      omega
  have h2ne : (2 ^ b : ℂ) ≠ 0 := pow_ne_zero b (by norm_num)
  rcases hmod_cases with hm | hm
  · rw [hm, Nat.cast_add]
    have hmul : Complex.exp (2 * (π : ℂ) * Complex.I * (bitsToNat xv : ℂ) / (2 ^ b : ℂ)) *
        Complex.exp (-(2 * (π : ℂ) * Complex.I * ((bitsToNat xv : ℂ) + (bitsToNat y : ℂ)) /
          (2 ^ b : ℂ))) =
        Complex.exp (-(2 * (π : ℂ) * Complex.I * (bitsToNat y : ℂ) / (2 ^ b : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; field_simp [h2ne]; ring
    calc (((Real.sqrt (2 ^ b))⁻¹ : ℝ) : ℂ) *
            Complex.exp (-(2 * (π : ℂ) * Complex.I * (bitsToNat y : ℂ) / (2 ^ b : ℂ)))
        = (((Real.sqrt (2 ^ b))⁻¹ : ℝ) : ℂ) *
            (Complex.exp (2 * (π : ℂ) * Complex.I * (bitsToNat xv : ℂ) / (2 ^ b : ℂ)) *
              Complex.exp (-(2 * (π : ℂ) * Complex.I * ((bitsToNat xv : ℂ) + (bitsToNat y : ℂ)) /
                (2 ^ b : ℂ)))) := by rw [hmul]
      _ = _ := by ring
  · have hcast : (((bitsToNat xv + bitsToNat y) % 2 ^ b : ℕ) : ℂ) =
        (bitsToNat xv : ℂ) + (bitsToNat y : ℂ) - (2 ^ b : ℂ) := by
      have : (((bitsToNat xv + bitsToNat y) % 2 ^ b : ℕ) : ℂ) + (2 ^ b : ℂ) =
          (bitsToNat xv : ℂ) + (bitsToNat y : ℂ) := by exact_mod_cast hm
      linear_combination this
    rw [hcast]
    have hexp2pi : Complex.exp (2 * (π : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
    have hmul : Complex.exp (2 * (π : ℂ) * Complex.I * (bitsToNat xv : ℂ) / (2 ^ b : ℂ)) *
        Complex.exp (-(2 * (π : ℂ) * Complex.I *
          ((bitsToNat xv : ℂ) + (bitsToNat y : ℂ) - (2 ^ b : ℂ)) / (2 ^ b : ℂ))) =
        Complex.exp (-(2 * (π : ℂ) * Complex.I * (bitsToNat y : ℂ) / (2 ^ b : ℂ))) := by
      rw [← Complex.exp_add]
      have harg : 2 * (π : ℂ) * Complex.I * (bitsToNat xv : ℂ) / (2 ^ b : ℂ) +
          -(2 * (π : ℂ) * Complex.I *
            ((bitsToNat xv : ℂ) + (bitsToNat y : ℂ) - (2 ^ b : ℂ)) / (2 ^ b : ℂ)) =
          -(2 * (π : ℂ) * Complex.I * (bitsToNat y : ℂ) / (2 ^ b : ℂ)) +
            2 * (π : ℂ) * Complex.I := by field_simp [h2ne]; ring
      rw [harg, Complex.exp_add, hexp2pi, mul_one]
    calc (((Real.sqrt (2 ^ b))⁻¹ : ℝ) : ℂ) *
            Complex.exp (-(2 * (π : ℂ) * Complex.I * (bitsToNat y : ℂ) / (2 ^ b : ℂ)))
        = (((Real.sqrt (2 ^ b))⁻¹ : ℝ) : ℂ) *
            (Complex.exp (2 * (π : ℂ) * Complex.I * (bitsToNat xv : ℂ) / (2 ^ b : ℂ)) *
              Complex.exp (-(2 * (π : ℂ) * Complex.I *
                ((bitsToNat xv : ℂ) + (bitsToNat y : ℂ) - (2 ^ b : ℂ)) / (2 ^ b : ℂ)))) := by
            rw [hmul]
      _ = _ := by ring

/-- Sequential CNOT fanout from control `z` to every qubit of `W.yReg` (`0` T-gates). -/
def cnotRegCircuit {m b : ℕ} (z : Fin m) (tgt : Fin b → Fin m) (hdisj : ∀ j, z ≠ tgt j) :
    LayeredCircuit m :=
  LayeredCircuit.appendList
    ((List.finRange b).map fun j ↦ LayeredCircuit.single (CliffordTGate.cnot z (tgt j) (hdisj j)))

theorem cnotRegCircuit_tCount {m b : ℕ} (z : Fin m) (tgt : Fin b → Fin m)
    (hdisj : ∀ j, z ≠ tgt j) : (cnotRegCircuit z tgt hdisj).tCount = 0 := by
  simp only [cnotRegCircuit, LayeredCircuit.tCount_appendList, List.map_map, Function.comp_def]
  rw [List.sum_eq_zero_iff]
  intro k hk
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
  simp

theorem cnotRegCircuit_eval_ket {m b : ℕ} (z : Fin m) (tgt : Fin b → Fin m)
    (htgt : Function.Injective tgt) (hdisj : ∀ j, z ≠ tgt j) (x : Fin m → Bool) :
    (cnotRegCircuit z tgt hdisj).eval (ket x) =
      ket (fun q ↦ if ∃ j : Fin b, tgt j = q then x q ^^ x z else x q) := by
  have haux : ∀ (l : List (Fin b)), l.Nodup → ∀ y : Fin m → Bool,
      (LayeredCircuit.appendList
        (l.map fun j ↦ LayeredCircuit.single (CliffordTGate.cnot z (tgt j) (hdisj j)))).eval
        (ket y) =
      ket (fun q ↦ if ∃ j ∈ l, tgt j = q then y q ^^ y z else y q) := by
    intro l
    induction l with
    | nil => intro _ y; simp
    | cons j js ih =>
      intro hnd y
      obtain ⟨hj_not, hjs_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, LayeredCircuit.eval_appendList, List.foldl_cons]
      rw [← LayeredCircuit.eval_appendList, LayeredCircuit.eval_single,
        CliffordTGate.eval_cnot_ket, ih hjs_nd]
      congr 1; funext q
      rw [Function.update_of_ne (hdisj j)]
      by_cases hqjs : ∃ i ∈ js, tgt i = q
      · obtain ⟨i, hi, rfl⟩ := hqjs
        have hne : tgt i ≠ tgt j := fun h ↦ hj_not (htgt h ▸ hi)
        have h1 : ∃ i' ∈ js, tgt i' = tgt i := ⟨i, hi, rfl⟩
        have h2 : ∃ i' ∈ j :: js, tgt i' = tgt i := ⟨i, List.mem_cons_of_mem _ hi, rfl⟩
        simp only [h1, h2, ↓reduceIte, Function.update_of_ne hne]
      · by_cases hqj : q = tgt j
        · subst hqj
          have h2 : ∃ i' ∈ j :: js, tgt i' = tgt j := ⟨j, List.mem_cons_self .., rfl⟩
          simp only [hqjs, h2, ↓reduceIte, Function.update_self]
        · have h2 : ¬∃ i' ∈ j :: js, tgt i' = q := by
            rintro ⟨i', hi', rfl⟩
            rcases List.mem_cons.mp hi' with rfl | hm
            · exact hqj rfl
            · exact hqjs ⟨i', hm, rfl⟩
          simp only [hqjs, h2, ↓reduceIte, Function.update_of_ne hqj]
  rw [cnotRegCircuit, haux (List.finRange b) (List.nodup_finRange b) x]
  congr 1; funext q
  have hiff : (∃ j ∈ List.finRange b, tgt j = q) ↔ (∃ j : Fin b, tgt j = q) := by
    simp [List.mem_finRange]
  rw [if_congr hiff rfl rfl]

/-- Signed controlled adder `Cadd_± = CNOT_b(z; y) · Add · CNOT_b(z; y)` (`main.tex:739`):
applies `Add` when `z = 0` and `Add†` when `z =
  1` using `8 * (b - 1)` T-gates (`0` extra T-gates). -/
def caddSignedCircuit {m b : ℕ} (W : AddWires m b) (z : Fin m)
    (hzY : ∀ j, z ≠ W.yReg j) : LayeredCircuit m :=
  LayeredCircuit.appendList
    [cnotRegCircuit z W.yReg hzY,
     addCircuit W,
     cnotRegCircuit z W.yReg hzY]

theorem caddSignedCircuit_tCount {m b : ℕ} (W : AddWires m b) (z : Fin m)
    (hzY : ∀ j, z ≠ W.yReg j) : (caddSignedCircuit W z hzY).tCount = 8 * (b - 1) := by
  simp only [caddSignedCircuit, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, cnotRegCircuit_tCount, addCircuit_tCount, zero_add, add_zero]

/-- **Exact signed phase-gradient theorem (`main.tex:739`)**: on `|x⟩|ℱ_b⟩|0^b⟩|z⟩`,
`caddSignedCircuit` multiplies by `e^{+2πi x/2^b}` when `z = 0` and `e^{-2πi x/2^b}` when
`z = 1`, realizing `e^{2πi (x / 2^b) Z}` on target qubit `z`. -/
theorem caddSignedCircuit_eval_fourier {m b : ℕ} (W : AddWires m b) (z : Fin m)
    (_hzX : ∀ j, z ≠ W.xReg j) (hzY : ∀ j, z ≠ W.yReg j) (_hzC : ∀ j, z ≠ W.carry j)
    (base : Fin m → Bool) (hc : ∀ j : Fin b, base (W.carry j) = false) :
    let initState : Qubits m :=
      ∑ y : Fin b → Bool, (fourierState b).ofLp y •
        ket (fun q ↦ if h : ∃ j : Fin b, W.yReg j = q then y h.choose else base q)
    (caddSignedCircuit W z hzY).eval initState =
      Complex.exp ((if base z then (-1 : ℂ) else 1) *
        (2 * (π : ℂ) * Complex.I * (bitsToNat (fun j ↦ base (W.xReg j)) : ℂ) / (2 ^ b : ℂ))) •
        initState := by
  intro initState
  let embState (y : Fin b → Bool) : Fin m → Bool :=
    fun q ↦ if h : ∃ j : Fin b, W.yReg j = q then y h.choose else base q
  have hbaseZ : ∀ y, embState y z = base z := fun y ↦ by
    have hn : ¬∃ j : Fin b, W.yReg j = z := fun ⟨j, h⟩ ↦ hzY j h.symm
    simp [embState, hn]
  simp only [caddSignedCircuit, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
  cases hzb : base z
  · -- `z = false`: both `cnotRegCircuit` steps act as the identity!
    have hcnot_id : (cnotRegCircuit z W.yReg hzY).eval initState = initState := by
      change (cnotRegCircuit z W.yReg hzY).eval
          (∑ y : Fin b → Bool, (fourierState b).ofLp y • ket (embState y)) =
        ∑ y : Fin b → Bool, (fourierState b).ofLp y • ket (embState y)
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_smul, cnotRegCircuit_eval_ket z W.yReg W.injY hzY]
      congr 2; funext q
      rw [hbaseZ y, hzb]; simp
    rw [hcnot_id, addCircuit_fourier_eigenstate W base hc, map_smul, hcnot_id]
    simp
  · -- `z = true`: `cnotRegCircuit` flips every bit of `W.yReg`, conjugating `|ℱ_b⟩`!
    let flipEquiv : (Fin b → Bool) ≃ (Fin b → Bool) :=
      ⟨fun y j ↦ !y j, fun y j ↦ !y j, fun y ↦ funext fun j ↦ Bool.not_not _,
       fun y ↦ funext fun j ↦ Bool.not_not _⟩
    have hbits_not : ∀ y : Fin b → Bool, bitsToNat (fun j ↦ !y j) + bitsToNat y = 2 ^ b - 1 := by
      intro y
      have hsum : bitsToNat (fun j ↦ !y j) + bitsToNat y =
          (Finset.univ : Finset (Fin b)).sum fun j ↦ 2 ^ j.1 := by
        simp only [bitsToNat_eq_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rcases Bool.eq_false_or_eq_true (y j) with hy | hy <;> simp [hy]
      rw [hsum]
      have hgeom : ∀ k : ℕ, (Finset.univ : Finset (Fin k)).sum (fun j ↦ 2 ^ j.1) = 2 ^ k - 1 := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
      exact hgeom b
    let conjState : Qubits m :=
      ∑ y : Fin b → Bool, star ((fourierState b).ofLp y) • ket (embState y)
    have hcnot_step : ∀ u : (Fin b → Bool) → ℂ,
        (cnotRegCircuit z W.yReg hzY).eval (∑ y : Fin b → Bool, u y • ket (embState y)) =
          ∑ y : Fin b → Bool, u (flipEquiv y) • ket (embState y) := by
      intro u
      rw [map_sum]
      conv_rhs => rw [← Equiv.sum_comp flipEquiv]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_smul, cnotRegCircuit_eval_ket z W.yReg W.injY hzY]
      have heq : (fun q ↦ if ∃ j : Fin b, W.yReg j = q then embState y q ^^ embState y z
          else embState y q) = embState (flipEquiv y) := by
        funext q; rw [hbaseZ y, hzb]
        by_cases hq : ∃ j : Fin b, W.yReg j = q
        · simp [hq, embState, flipEquiv]
        · simp [hq, embState]
      rw [heq]
      have hff : flipEquiv (flipEquiv y) = y := flipEquiv.left_inv y
      rw [hff]
    -- `fourierState b (flipEquiv y) = c₀ * star (fourierState b y)` where `c₀ =
    -- e^{-2πi(2^b-1)/2^b}`.
    set c₀ : ℂ := Complex.exp (-(2 * (π : ℂ) * Complex.I * ((2 ^ b - 1 : ℕ) : ℂ) / (2 ^ b : ℂ)))
    have h2ne : (2 ^ b : ℂ) ≠ 0 := pow_ne_zero b (by norm_num)
    have hfour_flip : ∀ y : Fin b → Bool,
        (fourierState b).ofLp (flipEquiv y) = c₀ * star ((fourierState b).ofLp y) := fun y ↦ by
      simp only [fourierState_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj]
      have hconj_arg : (starRingEnd ℂ)
        (-(2 * (π : ℂ) * Complex.I * (bitsToNat y : ℂ) / (2 ^ b : ℂ))) =
          2 * (π : ℂ) * Complex.I * (bitsToNat y : ℂ) / (2 ^ b : ℂ) := by
        simp [Complex.conj_I, Complex.conj_ofReal, map_pow, map_ofNat]; ring
      rw [hconj_arg]
      have hcast : (bitsToNat (flipEquiv y) : ℂ) = ((2 ^ b - 1 : ℕ) : ℂ) - (bitsToNat y : ℂ) := by
        have h1 : (bitsToNat (flipEquiv y) : ℂ) + (bitsToNat y : ℂ) = ((2 ^ b - 1 : ℕ) : ℂ) := by
          exact_mod_cast hbits_not y
        linear_combination h1
      rw [hcast]
      have hexp : Complex.exp (-(2 * (π : ℂ) * Complex.I *
          (((2 ^ b - 1 : ℕ) : ℂ) - (bitsToNat y : ℂ)) / (2 ^ b : ℂ))) =
          c₀ * Complex.exp (2 * (π : ℂ) * Complex.I * (bitsToNat y : ℂ) / (2 ^ b : ℂ)) := by
        dsimp only [c₀]; rw [← Complex.exp_add]; congr 1; field_simp [h2ne]; ring
      rw [hexp]; ring
    -- Apply `addCircuit W` to `conjState`: since `addCircuit` maps each basis ket `embState y`
    -- to `embState (addPerm y)` with coefficient `1`, conjugating `addCircuit_fourier_eigenstate`
    -- coordinatewise yields the conjugate eigenvalue `e^{-2πi x / 2^b}`!
    have hadd_conj : (addCircuit W).eval conjState =
        Complex.exp (-(2 * (π : ℂ) * Complex.I * (bitsToNat (fun j ↦ base (W.xReg j)) : ℂ) /
          (2 ^ b : ℂ))) • conjState := by
      have h1 := addCircuit_fourier_eigenstate W base hc
      have hstar_vec : ∀ u : (Fin b → Bool) → ℂ,
          (addCircuit W).eval (∑ y : Fin b → Bool, star (u y) • ket (embState y)) =
            WithLp.toLp 2 fun w ↦
              star (((addCircuit W).eval (∑ y : Fin b → Bool, u y • ket (embState y))).ofLp w) := by
        intro u
        have hket_add : ∀ y, (addCircuit W).eval (ket (embState y)) =
            ket (fun q ↦ if h : ∃ j : Fin b, W.yReg j = q then
              embState y (W.xReg h.choose) ^^ embState y (W.yReg h.choose) ^^
                addCarry (fun i ↦ embState y (W.xReg i)) (fun i ↦ embState y (W.yReg i)) h.choose.1
              else embState y q) := fun y ↦ addCircuit_eval_ket W (embState y) (fun j ↦ by
          have hn : ¬∃ i : Fin b, W.yReg i = W.carry j := fun ⟨i, h⟩ ↦ W.disjYC i j h
          simp [embState, hn, hc j])
        rw [map_sum, map_sum]
        simp_rw [map_smul, hket_add]
        ext w
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, star_sum, star_mul', ket_apply]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> simp
      rw [show conjState = ∑ y, star ((fourierState b).ofLp y) • ket (embState y) from rfl,
        hstar_vec (fun y ↦ (fourierState b).ofLp y), h1]
      ext w
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        star_mul', star_sum, ket_apply]
      have hconj_e : star (Complex.exp (2 * (π : ℂ) * Complex.I *
          (bitsToNat (fun j ↦ base (W.xReg j)) : ℂ) / (2 ^ b : ℂ))) =
          Complex.exp (-(2 * (π : ℂ) * Complex.I *
            (bitsToNat (fun j ↦ base (W.xReg j)) : ℂ) / (2 ^ b : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp [Complex.conj_I, Complex.conj_ofReal, map_pow, map_ofNat]
        ring
      rw [hconj_e]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
    have hfirst : (cnotRegCircuit z W.yReg hzY).eval initState = c₀ • conjState := by
      rw [show initState = ∑ y, (fourierState b).ofLp y • ket (embState y) from rfl, hcnot_step]
      simp_rw [hfour_flip, mul_smul, ← Finset.smul_sum]; rfl
    have hsecond : (cnotRegCircuit z W.yReg hzY).eval (c₀ • conjState) = initState := by
      rw [← hfirst, ← LayeredCircuit.eval_append]
      -- `cnotRegCircuit` is self-inverse!
      have hinv : (cnotRegCircuit z W.yReg hzY).eval
          ((cnotRegCircuit z W.yReg hzY).eval initState) = initState := by
        rw [show initState = ∑ y, (fourierState b).ofLp y • ket (embState y) from rfl,
          hcnot_step, hcnot_step]
        refine Finset.sum_congr rfl fun y _ ↦ by simp [flipEquiv]
      rw [LayeredCircuit.eval_append, hinv]
    rw [hfirst, map_smul, hadd_conj, smul_comm, map_smul, hsecond]
    simp

/-- **Formalization Note (`main.tex:735`)**: the literal expression
`Add ⊗ |0⟩⟨0| + Add ⊗ |1⟩⟨1|` (missing the `†` on the second `Add`) equals `Add ⊗ I` and
therefore applies a state-independent global phase rather than `e^{2πi (x / 2^b) Z}`. -/
theorem cadd_literal_eq_tensor_id {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    let P0 : Matrix Bool Bool ℂ := Matrix.of fun a b ↦ if a = false ∧ b = false then 1 else 0
    let P1 : Matrix Bool Bool ℂ := Matrix.of fun a b ↦ if a = true ∧ b = true then 1 else 0
    Matrix.kroneckerMap (· * ·) U P0 + Matrix.kroneckerMap (· * ·) U P1 =
      Matrix.kroneckerMap (· * ·) U (1 : Matrix Bool Bool ℂ) := by
  intro P0 P1
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, P0, P1, Matrix.of_apply,
    Matrix.one_apply]
  cases a <;> cases b <;> simp

/-! ### Binary angle truncation & phase-gradient error (`main.tex:689, 713, 751`) -/

/-- `b`-bit integer truncation `a = ⌊2^b (θ - ⌊θ⌋)⌋ ∈ [0, 2^b)` (`main.tex:689`). -/
noncomputable def angleTruncation (b : ℕ) (θ : ℝ) : ℕ :=
  Int.toNat (Int.floor ((2 : ℝ) ^ b * (θ - Int.floor θ)))

theorem angleTruncation_lt (b : ℕ) (θ : ℝ) : angleTruncation b θ < 2 ^ b := by
  unfold angleTruncation
  have hfrac_nonneg : 0 ≤ θ - Int.floor θ := sub_nonneg.mpr (Int.floor_le θ)
  have hfrac_lt : θ - Int.floor θ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one θ)
  have hmul_nonneg : 0 ≤ (2 : ℝ) ^ b * (θ - Int.floor θ) := by positivity
  have hmul_lt : (2 : ℝ) ^ b * (θ - Int.floor θ) < (2 : ℝ) ^ b := by
    calc (2 : ℝ) ^ b * (θ - Int.floor θ) < (2 : ℝ) ^ b * 1 :=
          mul_lt_mul_of_pos_left hfrac_lt (by positivity)
      _ = (2 : ℝ) ^ b := mul_one _
  have hfl_lt : Int.floor ((2 : ℝ) ^ b * (θ - Int.floor θ)) < (2 ^ b : ℤ) := by
    rw [Int.floor_lt]; exact_mod_cast hmul_lt
  have hfl_nn : 0 ≤ Int.floor ((2 : ℝ) ^ b * (θ - Int.floor θ)) := Int.floor_nonneg.mpr hmul_nonneg
  have h2b : ((2 ^ b : ℕ) : ℤ) = (2 : ℤ) ^ b := by push_cast; rfl
  omega

theorem angleTruncation_error_lt (b : ℕ) (θ : ℝ) :
    |(angleTruncation b θ : ℝ) / (2 : ℝ) ^ b - (θ - Int.floor θ)| < 1 / (2 : ℝ) ^ b := by
  unfold angleTruncation
  have hfrac_nonneg : 0 ≤ θ - Int.floor θ := sub_nonneg.mpr (Int.floor_le θ)
  have hmul_nn : 0 ≤ (2 : ℝ) ^ b * (θ - Int.floor θ) := by positivity
  have hfl_nn : 0 ≤ Int.floor ((2 : ℝ) ^ b * (θ - Int.floor θ)) := Int.floor_nonneg.mpr hmul_nn
  have hcast : ((Int.toNat (Int.floor ((2 : ℝ) ^ b * (θ - Int.floor θ))) : ℕ) : ℝ) =
      (Int.floor ((2 : ℝ) ^ b * (θ - Int.floor θ)) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  rw [hcast]
  have hle := Int.floor_le ((2 : ℝ) ^ b * (θ - Int.floor θ))
  have hlt := Int.lt_floor_add_one ((2 : ℝ) ^ b * (θ - Int.floor θ))
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h2pos]
    have hmul : (-(1 / (2 : ℝ) ^ b) + (θ - Int.floor θ)) * (2 : ℝ) ^ b =
        -1 + (2 : ℝ) ^ b * (θ - Int.floor θ) := by field_simp [h2pos.ne']
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h2pos]
    have hmul : (1 / (2 : ℝ) ^ b + (θ - Int.floor θ)) * (2 : ℝ) ^ b =
        1 + (2 : ℝ) ^ b * (θ - Int.floor θ) := by field_simp [h2pos.ne']
    linarith

/-- Exact phase-error bound `‖e^{i 2π θ} - e^{i 2π a / 2^b}‖ ≤ 2π / 2^b` (`main.tex:713, 751`). -/
theorem norm_exp_angleTruncation_sub_le (b : ℕ) (θ : ℝ) :
    ‖Complex.exp (2 * (π : ℂ) * Complex.I * (θ : ℂ)) -
      Complex.exp (2 * (π : ℂ) * Complex.I * ((angleTruncation b θ : ℝ) / (2 : ℝ) ^ b : ℝ))‖ ≤
      2 * π / (2 : ℝ) ^ b := by
  have hper : Complex.exp (2 * (π : ℂ) * Complex.I * (θ : ℂ)) =
      Complex.exp (2 * (π : ℂ) * Complex.I * ((θ - Int.floor θ : ℝ) : ℂ)) := by
    have hsplit : 2 * (π : ℂ) * Complex.I * (θ : ℂ) =
        2 * (π : ℂ) * Complex.I * ((θ - Int.floor θ : ℝ) : ℂ) +
        (Int.floor θ : ℤ) * (2 * (π : ℂ) * Complex.I) := by push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper]
  set δ : ℝ := (θ - Int.floor θ) - (angleTruncation b θ : ℝ) / (2 : ℝ) ^ b
  have hδ : |δ| ≤ 1 / (2 : ℝ) ^ b := by
    rw [abs_sub_comm]; exact le_of_lt (angleTruncation_error_lt b θ)
  have hfactor : Complex.exp (2 * (π : ℂ) * Complex.I * ((θ - Int.floor θ : ℝ) : ℂ)) -
      Complex.exp (2 * (π : ℂ) * Complex.I * ((angleTruncation b θ : ℝ) / (2 : ℝ) ^ b : ℝ)) =
      Complex.exp (2 * (π : ℂ) * Complex.I * ((angleTruncation b θ : ℝ) / (2 : ℝ) ^ b : ℝ)) *
        (Complex.exp ((2 * π * δ : ℝ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; simp only [δ]; push_cast; ring
  rw [hfactor, norm_mul]
  have hu : ‖Complex.exp (2 * (π : ℂ) * Complex.I *
      ((angleTruncation b θ : ℝ) / (2 : ℝ) ^ b : ℝ))‖ = 1 := by
    have heq : 2 * (π : ℂ) * Complex.I * ((angleTruncation b θ : ℝ) / (2 : ℝ) ^ b : ℝ) =
        ((2 * π * ((angleTruncation b θ : ℝ) / (2 : ℝ) ^ b) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hu, one_mul]
  -- `‖e^{i t} - 1‖ = 2 |sin(t/2)| ≤ |t|` for every `t : ℝ`.
  have hchord : ∀ t : ℝ, ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := fun t ↦ by
    have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
      rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
      have hcos : Complex.cos (t : ℂ) = (Real.cos t : ℂ) := (Complex.ofReal_cos t).symm
      have hsin : Complex.sin (t : ℂ) = (Real.sin t : ℂ) := (Complex.ofReal_sin t).symm
      rw [hcos, hsin]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re,
        Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.one_im]
      have h1 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_two_mul (t / 2)
        have hcs := Real.cos_sq_add_sin_sq (t / 2)
        have ht : 2 * (t / 2) = t := by ring
        rw [ht] at this; linarith
      have h2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have := Real.sin_two_mul (t / 2)
        have ht : 2 * (t / 2) = t := by ring
        rw [ht] at this; exact this
      have hcs := Real.cos_sq_add_sin_sq (t / 2)
      rw [h1, h2]
      linear_combination 4 * Real.sin (t / 2) ^ 2 * hcs
    have hsin_le : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsq_le : 4 * Real.sin (t / 2) ^ 2 ≤ t ^ 2 := by
      have h1 : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
        nlinarith [abs_nonneg (Real.sin (t / 2)), abs_nonneg (t / 2)]
      linarith
    have hfin : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
      rw [hsq, sq_abs]; exact hsq_le
    nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]
  calc ‖Complex.exp ((2 * π * δ : ℝ) * Complex.I) - 1‖
      ≤ |2 * π * δ| := hchord (2 * π * δ)
    _ = 2 * π * |δ| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    _ ≤ 2 * π * (1 / (2 : ℝ) ^ b) := mul_le_mul_of_nonneg_left hδ (by positivity)
    _ = 2 * π / (2 : ℝ) ^ b := by ring


end Papers.arxiv_1812_00954
