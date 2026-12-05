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

public import Papers.arxiv_1812_00954.SelectSwap
public import Papers.arxiv_1812_00954.PhaseGradient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Dirty-Qubit Phase-Gradient Multiplexers and Probability-Tree Angles

This module formalizes the dirty-qubit phase-gradient `Z`- and `Y`-rotation multiplexers
(`main.tex:739-755`) and the Grover–Rudolph / Shende–Bullock–Markov binary probability tree
(`main.tex:298-320`) from Low, Kliuchnikov, and Schaeffer (`arXiv:1812.00954`).

## Main definitions

* `spNatToBits`: LSB-first `b`-bit binary encoding of a natural number.
* `PhaseMuxWires`, `phaseMultiplexerCircuit`, `yRotMultiplexerCircuit`: dirty-qubit phase-gradient
  `Z`- and `Y`-rotation multiplexers (`main.tex:739-755`).
* `prefixProb`, `treeAngle`, `treeState`, `finalPhase`: binary probability tree and exact angles.

## Main results

* `phaseMultiplexerCircuit_eval_fourier`, `yRotMultiplexerCircuit_eval_fourier_zero`,
  `yRotMultiplexerCircuit_eval_fourier_angle_zero`: exact catalyst-space multiplexer semantics.
* `cos_sin_angleTruncation_err_sq`: quadratic `b`-bit angle quantization bound.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex
open scoped BigOperators

/-! ### Binary encoding and block-count helpers -/

/-- LSB-first `b`-bit binary representation of `k : ℕ`. -/
@[expose] def spNatToBits (b k : ℕ) : Fin b → Bool :=
  fun j ↦ Nat.testBit k j.1

theorem spNatToBits_apply (b k : ℕ) (j : Fin b) : spNatToBits b k j = Nat.testBit k j.1 := rfl

theorem bitsToNat_spNatToBits {b k : ℕ} (hk : k < 2 ^ b) :
    bitsToNat (spNatToBits b k) = k := by
  induction b generalizing k with
  | zero =>
    simp only [pow_zero] at hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [bitsToNat_eq_sum]
  | succ b ih =>
    rw [bitsToNat_eq_sum, Fin.sum_univ_succ]
    have hrest : (∑ t : Fin b, if spNatToBits (b + 1) k t.succ then 2 ^ (t.succ : ℕ) else 0) =
        2 * bitsToNat (spNatToBits b (k / 2)) := by
      rw [bitsToNat_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [spNatToBits, Fin.val_succ, Nat.testBit_succ, pow_succ']
      by_cases hb : (k / 2).testBit t.1 = true
      · simp [hb]
      · simp [hb]
    rw [hrest, ih (by have := pow_succ' 2 b; omega)]
    simp only [spNatToBits, Fin.val_zero, pow_zero, Nat.testBit_zero]
    have hmod := Nat.div_add_mod k 2
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

theorem selectBlocks_pow {w l : ℕ} (hl : l ≤ w) :
    selectBlocks (2 ^ w) l = 2 ^ (w - l) := by
  simp only [selectBlocks_eq]
  have hpos : 0 < 2 ^ l := by positivity
  have hmul : 2 ^ w = 2 ^ l * 2 ^ (w - l) := by rw [← pow_add, Nat.add_sub_of_le hl]
  have hle : (2 ^ w + 2 ^ l - 1) / 2 ^ l ≤ 2 ^ (w - l) := by
    rw [Nat.div_le_iff_le_mul_add_pred hpos]; omega
  have hge : 2 ^ (w - l) ≤ (2 ^ w + 2 ^ l - 1) / 2 ^ l :=
    (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm, ← hmul]; omega)
  omega

/-! ### Dirty-qubit phase-gradient multiplexers (`main.tex:739-755`) -/

/-- Wire layout for a dirty-qubit phase-gradient multiplexer controlled on `w` index wires
(`2^l` dirty blocks of width `b`), targeting qubit `z` via catalyst `|ℱ_b⟩` on `grad`. -/
structure PhaseMuxWires (m w l b : ℕ) (hl : l ≤ w) where
  /-- Underlying `SelectSwapDirty` layout (`sel.out` holds the temporary `b`-bit angle). -/
  sel : SelectSwapDirtyWires m w l b hl
  /-- Phase-gradient Fourier catalyst register `|ℱ_b⟩`. -/
  grad : Fin b → Fin m
  /-- Clean carry ancillas for `caddSignedCircuit`. -/
  carry : Fin b → Fin m
  /-- Target rotation qubit `z`. -/
  z : Fin m
  /-- `grad` wires are distinct. -/
  injGrad : Function.Injective grad
  /-- `carry` wires are distinct. -/
  injCarry : Function.Injective carry
  /-- `grad` and `carry` are disjoint. -/
  disjGradCarry : ∀ i j, grad i ≠ carry j
  /-- `sel.out` and `grad` are disjoint. -/
  disjOutGrad : ∀ i j, sel.out i ≠ grad j
  /-- `sel.out` and `carry` are disjoint. -/
  disjOutCarry : ∀ i j, sel.out i ≠ carry j
  /-- `sel.idx` and `grad` are disjoint. -/
  disjIdxGrad : ∀ i j, sel.idx i ≠ grad j
  /-- `sel.idx` and `carry` are disjoint. -/
  disjIdxCarry : ∀ i j, sel.idx i ≠ carry j
  /-- `sel.anc` and `grad` are disjoint. -/
  disjAncGrad : ∀ i j, sel.anc i ≠ grad j
  /-- `sel.anc` and `carry` are disjoint. -/
  disjAncCarry : ∀ i j, sel.anc i ≠ carry j
  /-- `sel.dirty` and `grad` are disjoint. -/
  disjDirtyGrad : ∀ r i j, sel.dirty r i ≠ grad j
  /-- `sel.dirty` and `carry` are disjoint. -/
  disjDirtyCarry : ∀ r i j, sel.dirty r i ≠ carry j
  /-- `z` is disjoint from `sel.idx`. -/
  zNeIdx : ∀ i, z ≠ sel.idx i
  /-- `z` is disjoint from `sel.out`. -/
  zNeOut : ∀ i, z ≠ sel.out i
  /-- `z` is disjoint from `sel.anc`. -/
  zNeAnc : ∀ i, z ≠ sel.anc i
  /-- `z` is disjoint from `sel.dirty`. -/
  zNeDirty : ∀ r i, z ≠ sel.dirty r i
  /-- `z` is disjoint from `grad`. -/
  zNeGrad : ∀ i, z ≠ grad i
  /-- `z` is disjoint from `carry`. -/
  zNeCarry : ∀ i, z ≠ carry i

/-- The `AddWires` sub-layout inside `PhaseMuxWires`. -/
@[expose] def PhaseMuxWires.addWires {m w l b : ℕ} {hl : l ≤ w}
    (W : PhaseMuxWires m w l b hl) : AddWires m b where
  xReg := W.sel.out
  yReg := W.grad
  carry := W.carry
  injX := W.sel.injOut
  injY := W.injGrad
  injC := W.injCarry
  disjXY := W.disjOutGrad
  disjXC := W.disjOutCarry
  disjYC := W.disjGradCarry

/-- Embeds `|ℱ_b⟩` onto register `grad` with all remaining wires fixed to classical state `base`. -/
@[expose] noncomputable def fourierOnReg {m b : ℕ} (grad : Fin b → Fin m) (base : Fin m → Bool) :
    Qubits m :=
  ∑ y : Fin b → Bool, (fourierState b).ofLp y •
    ket (fun q ↦ if h : ∃ j : Fin b, grad j = q then y h.choose else base q)

theorem fourierOnReg_eq_sum {m b : ℕ} (grad : Fin b → Fin m) (base : Fin m → Bool) :
    fourierOnReg grad base =
      ∑ y : Fin b → Bool, (fourierState b).ofLp y •
        ket (fun q ↦ if h : ∃ j : Fin b, grad j = q then y h.choose else base q) := rfl

/-- Dirty-qubit phase-gradient `Z`-rotation multiplexer (`main.tex:739-755`):
loads `angleTruncation b (θ x)` into clean `sel.out`, applies `caddSignedCircuit`, and uncomputes
`sel.out` via the self-inverse `selectSwapDirty`. -/
noncomputable def phaseMultiplexerCircuit {m w l b : ℕ} {hl : l ≤ w}
    (W : PhaseMuxWires m w l b hl) (θ : ℕ → ℝ) : LayeredCircuit m :=
  let data : ℕ → Fin b → Bool := fun x ↦ spNatToBits b (angleTruncation b (θ x))
  let O := selectSwapDirty W.sel (2 ^ w) data
  LayeredCircuit.appendList [O, caddSignedCircuit W.addWires W.z W.zNeGrad, O]

theorem phaseMultiplexerCircuit_tCount_le {m w l b : ℕ} {hl : l ≤ w}
    (W : PhaseMuxWires m w l b hl) (θ : ℕ → ℝ) :
    (phaseMultiplexerCircuit W θ).tCount ≤
      2 * (16 * (selectBlocks (2 ^ w) l + (w - l)) + 16 * b * (2 ^ l - 1)) + 8 * (b - 1) := by
  simp only [phaseMultiplexerCircuit, LayeredCircuit.tCount_appendList, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hO := selectSwapDirty_tCount_le W.sel (2 ^ w)
    (fun x ↦ spNatToBits b (angleTruncation b (θ x)))
  have hC := caddSignedCircuit_tCount W.addWires W.z W.zNeGrad
  omega

/-- Exact action of `phaseMultiplexerCircuit` on `fourierOnReg W.grad base`: applies
`e^{± 2πi a_x / 2^b}` (`+` when `z = false`, `-` when `z = true`) where
`a_x = angleTruncation b (θ x)`, restoring `sel.out`, `sel.anc`, `carry`, and all dirty qubits. -/
theorem phaseMultiplexerCircuit_eval_fourier {m w l b : ℕ} {hl : l ≤ w}
    (W : PhaseMuxWires m w l b hl) (θ : ℕ → ℝ) (base : Fin m → Bool)
    (hanc : ∀ j : Fin (w - l), base (W.sel.anc j) = false)
    (hout : ∀ j : Fin b, base (W.sel.out j) = false)
    (hcarry : ∀ j : Fin b, base (W.carry j) = false) :
    (phaseMultiplexerCircuit W θ).eval (fourierOnReg W.grad base) =
      Complex.exp ((if base W.z then (-1 : ℂ) else 1) *
        (2 * (π : ℂ) * Complex.I *
          (angleTruncation b (θ (bitsToNat (fun j ↦ base (W.sel.idx j)))) : ℂ) /
          (2 ^ b : ℂ))) • fourierOnReg W.grad base := by
  set data : ℕ → Fin b → Bool := fun x ↦ spNatToBits b (angleTruncation b (θ x))
  set xIdx : ℕ := bitsToNat (fun j ↦ base (W.sel.idx j))
  set base' : Fin m → Bool := fun q ↦
    if h : ∃ i : Fin b, W.sel.out i = q then data xIdx h.choose else base q
  have hO1 : (selectSwapDirty W.sel (2 ^ w) data).eval (fourierOnReg W.grad base) =
      fourierOnReg W.grad base' := by
    simp only [fourierOnReg, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul]
    set xy : Fin m → Bool := fun q ↦ if h : ∃ j : Fin b, W.grad j = q then y h.choose else base q
    have hxy_anc : ∀ j : Fin (w - l), xy (W.sel.anc j) = false := fun j ↦ by
      have hn : ¬∃ i : Fin b, W.grad i = W.sel.anc j := fun ⟨i, h⟩ ↦ W.disjAncGrad j i h.symm
      simp [xy, hn, hanc j]
    have hxy_idx : (fun j ↦ xy (W.sel.idx j)) = fun j ↦ base (W.sel.idx j) := by
      funext j
      have hn : ¬∃ i : Fin b, W.grad i = W.sel.idx j := fun ⟨i, h⟩ ↦ W.disjIdxGrad j i h.symm
      simp [xy, hn]
    have hlt : bitsToNat (fun j ↦ xy (W.sel.idx j)) < 2 ^ w := bitsToNat_lt _
    rw [selectSwapDirty_eval_ket W.sel (2 ^ w) le_rfl data xy hxy_anc hlt]
    congr 2; funext q
    by_cases hqg : ∃ j : Fin b, W.grad j = q
    · obtain ⟨j, rfl⟩ := hqg
      have hno : ¬∃ i : Fin b, W.sel.out i = W.grad j := fun ⟨i, h⟩ ↦ W.disjOutGrad i j h
      have h1 : ∃ j' : Fin b, W.grad j' = W.grad j := ⟨j, rfl⟩
      simp [hno, xy, h1]
    · by_cases hqo : ∃ i : Fin b, W.sel.out i = q
      · obtain ⟨i, rfl⟩ := hqo
        have h1 : ∃ i' : Fin b, W.sel.out i' = W.sel.out i := ⟨i, rfl⟩
        have hc : h1.choose = i := W.sel.injOut h1.choose_spec
        simp [hqg, h1, hc, xy, hout i, hxy_idx, base', xIdx]
      · simp [hqg, hqo, xy, base']
  have hO2 : (selectSwapDirty W.sel (2 ^ w) data).eval (fourierOnReg W.grad base') =
      fourierOnReg W.grad base := by
    simp only [fourierOnReg, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul]
    set xy' : Fin m → Bool := fun q ↦ if h : ∃ j : Fin b, W.grad j = q then y h.choose else base' q
    have hxy_anc : ∀ j : Fin (w - l), xy' (W.sel.anc j) = false := fun j ↦ by
      have hn1 : ¬∃ i : Fin b, W.grad i = W.sel.anc j := fun ⟨i, h⟩ ↦ W.disjAncGrad j i h.symm
      have hn2 : ¬∃ i : Fin b, W.sel.out i = W.sel.anc j :=
        fun ⟨i, h⟩ ↦ W.sel.disjAncOut j i h.symm
      simp [xy', base', hn1, hn2, hanc j]
    have hxy_idx : (fun j ↦ xy' (W.sel.idx j)) = fun j ↦ base (W.sel.idx j) := by
      funext j
      have hn1 : ¬∃ i : Fin b, W.grad i = W.sel.idx j := fun ⟨i, h⟩ ↦ W.disjIdxGrad j i h.symm
      have hn2 : ¬∃ i : Fin b, W.sel.out i = W.sel.idx j :=
        fun ⟨i, h⟩ ↦ W.sel.disjIdxOut j i h.symm
      simp [xy', base', hn1, hn2]
    have hlt : bitsToNat (fun j ↦ xy' (W.sel.idx j)) < 2 ^ w := bitsToNat_lt _
    rw [selectSwapDirty_eval_ket W.sel (2 ^ w) le_rfl data xy' hxy_anc hlt]
    congr 2; funext q
    by_cases hqg : ∃ j : Fin b, W.grad j = q
    · obtain ⟨j, rfl⟩ := hqg
      have hno : ¬∃ i : Fin b, W.sel.out i = W.grad j := fun ⟨i, h⟩ ↦ W.disjOutGrad i j h
      have h1 : ∃ j' : Fin b, W.grad j' = W.grad j := ⟨j, rfl⟩
      simp [hno, xy', h1]
    · by_cases hqo : ∃ i : Fin b, W.sel.out i = q
      · obtain ⟨i, rfl⟩ := hqo
        have h1 : ∃ i' : Fin b, W.sel.out i' = W.sel.out i := ⟨i, rfl⟩
        have hc : h1.choose = i := W.sel.injOut h1.choose_spec
        simp [hqg, h1, hc, xy', base', hxy_idx, xIdx, hout i]
      · simp [hqg, hqo, xy', base']
  have hbase'_carry : ∀ j : Fin b, base' (W.addWires.carry j) = false := fun j ↦ by
    have hn : ¬∃ i : Fin b, W.sel.out i = W.carry j := fun ⟨i, h⟩ ↦ W.disjOutCarry i j h
    simp [base', PhaseMuxWires.addWires, hn, hcarry j]
  have hbase'_z : base' W.z = base W.z := by
    have hn : ¬∃ i : Fin b, W.sel.out i = W.z := fun ⟨i, h⟩ ↦ W.zNeOut i h.symm
    simp [base', hn]
  have hbase'_x : bitsToNat (fun j ↦ base' (W.addWires.xReg j)) =
      angleTruncation b (θ xIdx) := by
    have hfun : (fun j : Fin b ↦ base' (W.addWires.xReg j)) = data xIdx := by
      funext j
      have hex : ∃ i : Fin b, W.sel.out i = W.sel.out j := ⟨j, rfl⟩
      have hc : hex.choose = j := W.sel.injOut hex.choose_spec
      simp [base', PhaseMuxWires.addWires, hex, hc]
    rw [hfun]
    exact bitsToNat_spNatToBits (angleTruncation_lt b (θ xIdx))
  simp only [phaseMultiplexerCircuit, LayeredCircuit.eval_appendList, List.foldl_cons,
    List.foldl_nil]
  rw [hO1]
  have hcadd := caddSignedCircuit_eval_fourier W.addWires W.z W.zNeOut W.zNeGrad W.zNeCarry
    base' hbase'_carry
  change (selectSwapDirty W.sel (2 ^ w) data).eval
      ((caddSignedCircuit W.addWires W.z W.zNeGrad).eval (fourierOnReg W.grad base')) = _
  rw [show fourierOnReg W.grad base' = ∑ y : Fin b → Bool, (fourierState b).ofLp y •
      ket (fun q ↦ if h : ∃ j : Fin b, W.addWires.yReg j = q then y h.choose else base' q) from rfl,
    hcadd, hbase'_z, hbase'_x, map_smul]
  exact congrArg (_ • ·) hO2

/-- Dirty-qubit `Y`-rotation multiplexer `S · H · PhaseMux(-θ/(2π)) · H · S†` realizing
`e^{-i θ_x Y}` with zero global phase (`main.tex:298-320, 739`). -/
noncomputable def yRotMultiplexerCircuit {m w l b : ℕ} {hl : l ≤ w}
    (W : PhaseMuxWires m w l b hl) (θ : ℕ → ℝ) : LayeredCircuit m :=
  LayeredCircuit.appendList
    [LayeredCircuit.single (CliffordTGate.sdg W.z),
     LayeredCircuit.single (CliffordTGate.h W.z),
     phaseMultiplexerCircuit W (fun x ↦ -(θ x) / (2 * π)),
     LayeredCircuit.single (CliffordTGate.h W.z),
     LayeredCircuit.single (CliffordTGate.s W.z)]

theorem yRotMultiplexerCircuit_tCount_le {m w l b : ℕ} {hl : l ≤ w}
    (W : PhaseMuxWires m w l b hl) (θ : ℕ → ℝ) :
    (yRotMultiplexerCircuit W θ).tCount ≤
      2 * (16 * (selectBlocks (2 ^ w) l + (w - l)) + 16 * b * (2 ^ l - 1)) + 8 * (b - 1) := by
  simp only [yRotMultiplexerCircuit, LayeredCircuit.tCount_appendList, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, LayeredCircuit.tCount_single,
    CliffordTGate.isT_h, CliffordTGate.isT_s, CliffordTGate.isT_sdg,
    Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
  exact phaseMultiplexerCircuit_tCount_le W _

private theorem fourierOnReg_eval_sdg {m b : ℕ} (grad : Fin b → Fin m) (z : Fin m)
    (hz : ∀ j, z ≠ grad j) (base : Fin m → Bool) :
    (LayeredCircuit.single (CliffordTGate.sdg z)).eval (fourierOnReg grad base) =
      (if base z then -Complex.I else 1) • fourierOnReg grad base := by
  simp only [fourierOnReg, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, LayeredCircuit.eval_single, CliffordTGate.eval_sdg_ket, smul_comm]
  have hn : ¬∃ j : Fin b, grad j = z := fun ⟨j, h⟩ ↦ hz j h.symm
  simp [hn]

private theorem fourierOnReg_eval_s {m b : ℕ} (grad : Fin b → Fin m) (z : Fin m)
    (hz : ∀ j, z ≠ grad j) (base : Fin m → Bool) :
    (LayeredCircuit.single (CliffordTGate.s z)).eval (fourierOnReg grad base) =
      (if base z then Complex.I else 1) • fourierOnReg grad base := by
  simp only [fourierOnReg, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, LayeredCircuit.eval_single, CliffordTGate.eval_s_ket, smul_comm]
  have hn : ¬∃ j : Fin b, grad j = z := fun ⟨j, h⟩ ↦ hz j h.symm
  simp [hn]

private theorem fourierOnReg_eval_h {m b : ℕ} (grad : Fin b → Fin m) (z : Fin m)
    (hz : ∀ j, z ≠ grad j) (base : Fin m → Bool) :
    (LayeredCircuit.single (CliffordTGate.h z)).eval (fourierOnReg grad base) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (fourierOnReg grad (Function.update base z false) +
          (if base z then (-1 : ℂ) else 1) • fourierOnReg grad (Function.update base z true)) := by
  simp only [fourierOnReg, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, LayeredCircuit.eval_single, CliffordTGate.eval_h_ket]
  have hn : ¬∃ j : Fin b, grad j = z := fun ⟨j, h⟩ ↦ hz j h.symm
  have hupd : ∀ b' : Bool,
      Function.update (fun q ↦ if h : ∃ j : Fin b, grad j = q then y h.choose else base q) z b' =
      (fun q ↦
        if h : ∃ j : Fin b, grad j = q then y h.choose else Function.update base z b' q) := by
    intro b'; funext q
    by_cases hqz : q = z
    · subst hqz; simp [hn]
    · rw [Function.update_of_ne hqz]
      by_cases hqg : ∃ j : Fin b, grad j = q <;> simp [hqg, Function.update_of_ne hqz]
  simp only [hn, ↓reduceDIte, hupd false, hupd true]
  module

/-- Exact action of `yRotMultiplexerCircuit` when target qubit `W.z` starts in `|0⟩`:
rotates `|0⟩ ↦ cos(-α) |0⟩ + sin(-α) |1⟩` with zero global phase, where
`α = 2π · angleTruncation b (-θ_x / (2π)) / 2^b`. -/
theorem yRotMultiplexerCircuit_eval_fourier_zero {m w l b : ℕ} {hl : l ≤ w}
    (W : PhaseMuxWires m w l b hl) (θ : ℕ → ℝ) (base : Fin m → Bool)
    (hz : base W.z = false)
    (hanc : ∀ j : Fin (w - l), base (W.sel.anc j) = false)
    (hout : ∀ j : Fin b, base (W.sel.out j) = false)
    (hcarry : ∀ j : Fin b, base (W.carry j) = false) :
    let α : ℝ := 2 * π *
      (angleTruncation b (-(θ (bitsToNat (fun j ↦ base (W.sel.idx j)))) / (2 * π)) : ℝ) /
      (2 : ℝ) ^ b
    (yRotMultiplexerCircuit W θ).eval (fourierOnReg W.grad base) =
      ((Real.cos (-α) : ℝ) : ℂ) • fourierOnReg W.grad base +
      ((Real.sin (-α) : ℝ) : ℂ) • fourierOnReg W.grad (Function.update base W.z true) := by
  intro α
  let b0 := base
  set b1 := Function.update base W.z true
  have hb0_upd : Function.update base W.z false = base := Function.update_eq_self_iff.mpr hz.symm
  have hb1_upd0 : Function.update b1 W.z false = base := by
    simp only [b1, Function.update_idem, hb0_upd]
  have hb1_upd1 : Function.update b1 W.z true = b1 := by simp [b1]
  have hb1_z : b1 W.z = true := Function.update_self ..
  have hb1_anc : ∀ j : Fin (w - l), b1 (W.sel.anc j) = false := fun j ↦ by
    simp [b1, Function.update_of_ne (W.zNeAnc j).symm, hanc j]
  have hb1_out : ∀ j : Fin b, b1 (W.sel.out j) = false := fun j ↦ by
    simp [b1, Function.update_of_ne (W.zNeOut j).symm, hout j]
  have hb1_carry : ∀ j : Fin b, b1 (W.carry j) = false := fun j ↦ by
    simp [b1, Function.update_of_ne (W.zNeCarry j).symm, hcarry j]
  have hb1_idx : bitsToNat (fun j ↦ b1 (W.sel.idx j)) = bitsToNat (fun j ↦ base (W.sel.idx j)) := by
    congr 1; funext j; simp [b1, Function.update_of_ne (W.zNeIdx j).symm]
  simp only [yRotMultiplexerCircuit, LayeredCircuit.eval_appendList, List.foldl_cons,
    List.foldl_nil]
  rw [fourierOnReg_eval_sdg W.grad W.z W.zNeGrad base]
  simp only [hz, Bool.false_eq_true, ↓reduceIte, one_smul]
  rw [fourierOnReg_eval_h W.grad W.z W.zNeGrad base]
  simp only [hz, Bool.false_eq_true, ↓reduceIte, one_smul, hb0_upd]
  rw [map_smul, map_add,
    phaseMultiplexerCircuit_eval_fourier W _ b0 hanc hout hcarry,
    phaseMultiplexerCircuit_eval_fourier W _ b1 hb1_anc hb1_out hb1_carry]
  simp only [b0, hz, hb1_z, hb1_idx, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
    map_smul, map_add]
  rw [fourierOnReg_eval_h W.grad W.z W.zNeGrad base,
    fourierOnReg_eval_h W.grad W.z W.zNeGrad b1]
  simp only [hz, hb1_z, hb0_upd, hb1_upd0, hb1_upd1, Bool.false_eq_true, ↓reduceIte, one_smul,
    map_smul, map_add]
  rw [fourierOnReg_eval_s W.grad W.z W.zNeGrad base,
    fourierOnReg_eval_s W.grad W.z W.zNeGrad b1]
  simp only [hz, hb1_z, Bool.false_eq_true, ↓reduceIte, one_smul]
  have harg : 2 * (π : ℂ) * Complex.I *
      (angleTruncation b (-(θ (bitsToNat (fun j ↦ base (W.sel.idx j)))) / (2 * π)) : ℂ) /
      (2 ^ b : ℂ) = (α : ℂ) * Complex.I := by
    simp only [α]; push_cast; ring
  rw [harg]
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_mul, h1]; push_cast; rfl
  have hcos_eq : (Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-((α : ℂ) * Complex.I))) *
      (2 : ℂ)⁻¹ = ((Real.cos (-α) : ℝ) : ℂ) := by
    rw [Real.cos_neg, Complex.ofReal_cos, Complex.cos, div_eq_mul_inv, neg_mul]
  have hsin_eq : (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))) *
      (2 : ℂ)⁻¹ * Complex.I = ((Real.sin (-α) : ℝ) : ℂ) := by
    rw [Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]
    ring
  have hcomb :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Complex.exp ((α : ℂ) * Complex.I) •
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              (fourierOnReg W.grad base + Complex.I • fourierOnReg W.grad b1) +
          Complex.exp (-((α : ℂ) * Complex.I)) •
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              (fourierOnReg W.grad base + (-1 : ℂ) • Complex.I • fourierOnReg W.grad b1)) =
      ((Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-((α : ℂ) * Complex.I))) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) •
          fourierOnReg W.grad base +
      ((Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * Complex.I) •
          fourierOnReg W.grad b1 := by
    module
  rw [hcomb, hsq2, hcos_eq, hsin_eq]

/-- Exact action of `yRotMultiplexerCircuit` when target qubit `W.z` starts in `|1⟩`:
rotates `|1⟩ ↦ -sin(-α) |0⟩ + cos(-α) |1⟩` with zero global phase, where
`α = 2π · angleTruncation b (-θ_x / (2π)) / 2^b`. -/
theorem yRotMultiplexerCircuit_eval_fourier_one {m w l b : ℕ} {hl : l ≤ w}
    (W : PhaseMuxWires m w l b hl) (θ : ℕ → ℝ) (base : Fin m → Bool)
    (hz : base W.z = true)
    (hanc : ∀ j : Fin (w - l), base (W.sel.anc j) = false)
    (hout : ∀ j : Fin b, base (W.sel.out j) = false)
    (hcarry : ∀ j : Fin b, base (W.carry j) = false) :
    let α : ℝ := 2 * π *
      (angleTruncation b (-(θ (bitsToNat (fun j ↦ base (W.sel.idx j)))) / (2 * π)) : ℝ) /
      (2 : ℝ) ^ b
    (yRotMultiplexerCircuit W θ).eval (fourierOnReg W.grad base) =
      ((-(Real.sin (-α)) : ℝ) : ℂ) • fourierOnReg W.grad (Function.update base W.z false) +
      ((Real.cos (-α) : ℝ) : ℂ) • fourierOnReg W.grad base := by
  intro α
  set b0 := Function.update base W.z false
  let b1 := base
  have hb1_upd : Function.update base W.z true = base := Function.update_eq_self_iff.mpr hz.symm
  have hb0_upd0 : Function.update b0 W.z false = b0 := by simp [b0]
  have hb0_upd1 : Function.update b0 W.z true = base := by
    simp only [b0, Function.update_idem, hb1_upd]
  have hb0_z : b0 W.z = false := Function.update_self ..
  have hb0_anc : ∀ j : Fin (w - l), b0 (W.sel.anc j) = false := fun j ↦ by
    simp [b0, Function.update_of_ne (W.zNeAnc j).symm, hanc j]
  have hb0_out : ∀ j : Fin b, b0 (W.sel.out j) = false := fun j ↦ by
    simp [b0, Function.update_of_ne (W.zNeOut j).symm, hout j]
  have hb0_carry : ∀ j : Fin b, b0 (W.carry j) = false := fun j ↦ by
    simp [b0, Function.update_of_ne (W.zNeCarry j).symm, hcarry j]
  have hb0_idx : bitsToNat (fun j ↦ b0 (W.sel.idx j)) =
      bitsToNat (fun j ↦ base (W.sel.idx j)) := by
    congr 1; funext j; simp [b0, Function.update_of_ne (W.zNeIdx j).symm]
  simp only [yRotMultiplexerCircuit, LayeredCircuit.eval_appendList, List.foldl_cons,
    List.foldl_nil]
  rw [fourierOnReg_eval_sdg W.grad W.z W.zNeGrad base]
  simp only [hz, ↓reduceIte, map_smul]
  rw [fourierOnReg_eval_h W.grad W.z W.zNeGrad base]
  simp only [hz, ↓reduceIte, hb1_upd, map_smul, map_add]
  rw [phaseMultiplexerCircuit_eval_fourier W _ b0 hb0_anc hb0_out hb0_carry,
    phaseMultiplexerCircuit_eval_fourier W _ b1 hanc hout hcarry]
  simp only [b1, hz, hb0_z, hb0_idx, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
    map_smul]
  rw [fourierOnReg_eval_h W.grad W.z W.zNeGrad b0,
    fourierOnReg_eval_h W.grad W.z W.zNeGrad base]
  simp only [hz, hb0_z, hb1_upd, hb0_upd0, hb0_upd1, Bool.false_eq_true, ↓reduceIte, one_smul,
    map_smul, map_add]
  rw [fourierOnReg_eval_s W.grad W.z W.zNeGrad b0,
    fourierOnReg_eval_s W.grad W.z W.zNeGrad base]
  simp only [hz, hb0_z, Bool.false_eq_true, ↓reduceIte, one_smul]
  have harg : 2 * (π : ℂ) * Complex.I *
      (angleTruncation b (-(θ (bitsToNat (fun j ↦ base (W.sel.idx j)))) / (2 * π)) : ℂ) /
      (2 ^ b : ℂ) = (α : ℂ) * Complex.I := by
    simp only [α]; push_cast; ring
  rw [harg]
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_mul, h1]; push_cast; rfl
  have hcos_eq : ((-Complex.I) * Complex.I *
      (Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-((α : ℂ) * Complex.I))) *
      (2 : ℂ)⁻¹) = ((Real.cos (-α) : ℝ) : ℂ) := by
    rw [Real.cos_neg, Complex.ofReal_cos, Complex.cos]
    have hI2 : (-Complex.I) * Complex.I = (1 : ℂ) := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hI2, one_mul, div_eq_mul_inv, neg_mul]
  have hsin_eq : ((-Complex.I) *
      (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))) *
      (2 : ℂ)⁻¹) = ((-(Real.sin (-α)) : ℝ) : ℂ) := by
    rw [Real.sin_neg, neg_neg, Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]
    ring
  have hcomb :
      (-Complex.I) • (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Complex.exp ((α : ℂ) * Complex.I) •
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              (fourierOnReg W.grad b0 + Complex.I • fourierOnReg W.grad base) +
          (-1 : ℂ) • Complex.exp (-((α : ℂ) * Complex.I)) •
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              (fourierOnReg W.grad b0 + (-1 : ℂ) • Complex.I • fourierOnReg W.grad base)) =
      ((-Complex.I) *
        (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) •
          fourierOnReg W.grad b0 +
      ((-Complex.I) * Complex.I *
        (Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-((α : ℂ) * Complex.I))) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) •
          fourierOnReg W.grad base := by
    module
  rw [hcomb, hsq2, hsin_eq, hcos_eq]

/-- When `θ xIdx = 0`, `yRotMultiplexerCircuit` acts as the EXACT identity on `fourierOnReg W.grad
base` for BOTH `base W.z = false` and `base W.z = true` (crucial for controlled state prep!). -/
theorem yRotMultiplexerCircuit_eval_fourier_angle_zero {m w l b : ℕ} {hl : l ≤ w}
    (W : PhaseMuxWires m w l b hl) (θ : ℕ → ℝ) (base : Fin m → Bool)
    (hθ0 : θ (bitsToNat (fun j ↦ base (W.sel.idx j))) = 0)
    (hanc : ∀ j : Fin (w - l), base (W.sel.anc j) = false)
    (hout : ∀ j : Fin b, base (W.sel.out j) = false)
    (hcarry : ∀ j : Fin b, base (W.carry j) = false) :
    (yRotMultiplexerCircuit W θ).eval (fourierOnReg W.grad base) = fourierOnReg W.grad base := by
  set b0 := Function.update base W.z false
  set b1 := Function.update base W.z true
  have htrunc0 : angleTruncation b (-(0 : ℝ) / (2 * π)) = 0 := by
    have herr := angleTruncation_error_lt b 0
    simp only [neg_zero, zero_div]
    simp only [Int.floor_zero, Int.cast_zero, sub_zero,
      abs_of_nonneg (by positivity : 0 ≤ (angleTruncation b 0 : ℝ) / (2 : ℝ) ^ b)] at herr
    have hlt : (angleTruncation b 0 : ℝ) < 1 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
      exact (div_lt_div_iff_of_pos_right hpos).mp (by simpa using herr)
    exact Nat.lt_one_iff.mp (by exact_mod_cast hlt)
  have hb0_anc : ∀ j, b0 (W.sel.anc j) = false := fun j ↦ by
    simp [b0, Function.update_of_ne (W.zNeAnc j).symm, hanc j]
  have hb0_out : ∀ j, b0 (W.sel.out j) = false := fun j ↦ by
    simp [b0, Function.update_of_ne (W.zNeOut j).symm, hout j]
  have hb0_carry : ∀ j, b0 (W.carry j) = false := fun j ↦ by
    simp [b0, Function.update_of_ne (W.zNeCarry j).symm, hcarry j]
  have hb0_idx : bitsToNat (fun j ↦ b0 (W.sel.idx j)) = bitsToNat (fun j ↦ base (W.sel.idx j)) := by
    congr 1; funext j; simp [b0, Function.update_of_ne (W.zNeIdx j).symm]
  have hb1_anc : ∀ j, b1 (W.sel.anc j) = false := fun j ↦ by
    simp [b1, Function.update_of_ne (W.zNeAnc j).symm, hanc j]
  have hb1_out : ∀ j, b1 (W.sel.out j) = false := fun j ↦ by
    simp [b1, Function.update_of_ne (W.zNeOut j).symm, hout j]
  have hb1_carry : ∀ j, b1 (W.carry j) = false := fun j ↦ by
    simp [b1, Function.update_of_ne (W.zNeCarry j).symm, hcarry j]
  have hb1_idx : bitsToNat (fun j ↦ b1 (W.sel.idx j)) = bitsToNat (fun j ↦ base (W.sel.idx j)) := by
    congr 1; funext j; simp [b1, Function.update_of_ne (W.zNeIdx j).symm]
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_mul, h1]; push_cast; rfl
  simp only [yRotMultiplexerCircuit, LayeredCircuit.eval_appendList, List.foldl_cons,
    List.foldl_nil]
  rw [fourierOnReg_eval_sdg W.grad W.z W.zNeGrad base]
  simp only [map_smul]
  rw [fourierOnReg_eval_h W.grad W.z W.zNeGrad base]
  simp only [map_smul, map_add]
  rw [phaseMultiplexerCircuit_eval_fourier W _ b0 hb0_anc hb0_out hb0_carry,
    phaseMultiplexerCircuit_eval_fourier W _ b1 hb1_anc hb1_out hb1_carry]
  simp only [hb0_idx, hb1_idx, hθ0, htrunc0, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero,
    one_smul]
  rw [fourierOnReg_eval_h W.grad W.z W.zNeGrad b0,
    fourierOnReg_eval_h W.grad W.z W.zNeGrad b1]
  have hb0z : b0 W.z = false := Function.update_self ..
  have hb1z : b1 W.z = true := Function.update_self ..
  have hb00 : Function.update b0 W.z false = b0 := by simp [b0]
  have hb01 : Function.update b0 W.z true = b1 := by simp [b0, b1]
  have hb10 : Function.update b1 W.z false = b0 := by simp [b0, b1]
  have hb11 : Function.update b1 W.z true = b1 := by simp [b1]
  simp only [hb0z, hb1z, hb00, hb01, hb10, hb11, Bool.false_eq_true, ↓reduceIte, one_smul,
    map_smul, map_add]
  rw [fourierOnReg_eval_s W.grad W.z W.zNeGrad b0,
    fourierOnReg_eval_s W.grad W.z W.zNeGrad b1]
  simp only [hb0z, hb1z, Bool.false_eq_true, ↓reduceIte, one_smul]
  cases hbz : base W.z
  · have hbase0 : b0 = base := Function.update_eq_self_iff.mpr hbz.symm
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul, hbase0]
    have hlin : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (fourierOnReg W.grad base + Complex.I • fourierOnReg W.grad b1) +
         (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
           (fourierOnReg W.grad base + (-1 : ℂ) • Complex.I • fourierOnReg W.grad b1)) =
        (2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) •
          fourierOnReg W.grad base := by module
    rw [hlin, hsq2]; norm_num
  · have hbase1 : b1 = base := Function.update_eq_self_iff.mpr hbz.symm
    simp only [↓reduceIte, hbase1]
    have hlin : (-Complex.I) • (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (fourierOnReg W.grad b0 + Complex.I • fourierOnReg W.grad base) +
         (-1 : ℂ) • (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
           (fourierOnReg W.grad b0 + (-1 : ℂ) • Complex.I • fourierOnReg W.grad base)) =
        ((-Complex.I) * Complex.I *
          (2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))) •
          fourierOnReg W.grad base := by module
    rw [hlin, hsq2]; simp

/-- Squared chord bound for `yRotMultiplexerCircuit` angle truncation:
`(cos(-α) - cos θ)^2 + (sin(-α) - sin θ)^2 ≤ (2π / 2^b)^2`. -/
theorem cos_sin_angleTruncation_err_sq (b : ℕ) (θ : ℝ) :
    let α : ℝ := 2 * π * (angleTruncation b (-θ / (2 * π)) : ℝ) / (2 : ℝ) ^ b
    (Real.cos (-α) - Real.cos θ) ^ 2 + (Real.sin (-α) - Real.sin θ) ^ 2 ≤
      (2 * π / (2 : ℝ) ^ b) ^ 2 := by
  intro α
  have hnorm_sq : (Real.cos (-α) - Real.cos θ) ^ 2 + (Real.sin (-α) - Real.sin θ) ^ 2 =
      ‖Complex.exp (2 * (π : ℂ) * Complex.I * ((-θ / (2 * π) : ℝ) : ℂ)) -
        Complex.exp (2 * (π : ℂ) * Complex.I *
          ((angleTruncation b (-θ / (2 * π)) : ℝ) / (2 : ℝ) ^ b : ℝ))‖ ^ 2 := by
    have h1 : 2 * (π : ℂ) * Complex.I * ((-θ / (2 * π) : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast; field_simp [hpi]
    have h2 : 2 * (π : ℂ) * Complex.I *
        ((angleTruncation b (-θ / (2 * π)) : ℝ) / (2 : ℝ) ^ b : ℝ) =
        ((α : ℝ) : ℂ) * Complex.I := by
      simp only [α]; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    have hcs1 : Complex.cos ((-θ : ℝ) : ℂ) = (Real.cos (-θ) : ℂ) := (Complex.ofReal_cos _).symm
    have hsn1 : Complex.sin ((-θ : ℝ) : ℂ) = (Real.sin (-θ) : ℂ) := (Complex.ofReal_sin _).symm
    have hcs2 : Complex.cos ((α : ℝ) : ℂ) = (Real.cos α : ℂ) := (Complex.ofReal_cos _).symm
    have hsn2 : Complex.sin ((α : ℝ) : ℂ) = (Real.sin α : ℂ) := (Complex.ofReal_sin _).symm
    rw [hcs1, hsn1, hcs2, hsn2, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.sub_im,
      Complex.add_im, Complex.mul_im, zero_add, Real.cos_neg, Real.sin_neg]
    ring
  rw [hnorm_sq]
  have hle := norm_exp_angleTruncation_sub_le b (-θ / (2 * π))
  nlinarith [norm_nonneg (Complex.exp (2 * (π : ℂ) * Complex.I * ((-θ / (2 * π) : ℝ) : ℂ)) -
    Complex.exp (2 * (π : ℂ) * Complex.I *
      ((angleTruncation b (-θ / (2 * π)) : ℝ) / (2 : ℝ) ^ b : ℝ)))]

/-! ### Grover–Rudolph / Shende–Bullock–Markov binary probability tree (`main.tex:298-320`) -/

/-- Append a single bit `bit` to a length-`w` prefix `y : Fin w → Bool`. -/
@[expose] def snocBit {w : ℕ} (y : Fin w → Bool) (bit : Bool) : Fin (w + 1) → Bool :=
  fun j ↦ if h : j.1 < w then y ⟨j.1, h⟩ else bit

theorem snocBit_apply {w : ℕ} (y : Fin w → Bool) (bit : Bool) (j : Fin (w + 1)) :
    snocBit y bit j = if h : j.1 < w then y ⟨j.1, h⟩ else bit := rfl

/-- Prefix probability `p_y = ∑_{prefix_w(x) = y} |ψ_x|^2` (`main.tex:298`). -/
@[expose] noncomputable def prefixProb {n : ℕ} (ψ : Qubits n) {w : ℕ} (hw : w ≤ n)
    (y : Fin w → Bool) : ℝ :=
  ∑ x : Fin n → Bool, if ∀ j : Fin w, x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩ = y j then
    ‖ψ.ofLp x‖ ^ 2 else 0

theorem prefixProb_eq_sum {n : ℕ} (ψ : Qubits n) {w : ℕ} (hw : w ≤ n) (y : Fin w → Bool) :
    prefixProb ψ hw y =
      ∑ x : Fin n → Bool, if ∀ j : Fin w, x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩ = y j then
        ‖ψ.ofLp x‖ ^ 2 else 0 := rfl

theorem prefixProb_nonneg {n w : ℕ} (ψ : Qubits n) (hw : w ≤ n) (y : Fin w → Bool) :
    0 ≤ prefixProb ψ hw y :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

theorem prefixProb_zero {n : ℕ} (ψ : Qubits n) (y : Fin 0 → Bool) :
    prefixProb ψ (Nat.zero_le n) y = ‖ψ‖ ^ 2 := by
  simp [prefixProb, EuclideanSpace.norm_sq_eq]

theorem prefixProb_full {n : ℕ} (ψ : Qubits n) (x : Fin n → Bool) :
    prefixProb ψ le_rfl x = ‖ψ.ofLp x‖ ^ 2 := by
  simp only [prefixProb]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hzx
    have hne : ¬∀ j : Fin n, z ⟨j.1, j.2⟩ = x j := fun h ↦ hzx (funext h)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem prefixProb_split {n w : ℕ} (ψ : Qubits n) (hw : w + 1 ≤ n) (y : Fin w → Bool) :
    prefixProb ψ hw (snocBit y false) + prefixProb ψ hw (snocBit y true) =
      prefixProb ψ (Nat.le_of_succ_le hw) y := by
  simp only [prefixProb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpre : ∀ j : Fin w, x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hw)⟩ = y j
  · cases hxw : x ⟨w, hw⟩
    · have hf : ∀ j : Fin (w + 1), x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩ = snocBit y false j := by
        intro j; simp only [snocBit]; split_ifs with hj
        · exact hpre ⟨j.1, hj⟩
        · have : j.1 = w := by omega
          simpa [this] using hxw
      have ht : ¬∀ j : Fin (w + 1), x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩ = snocBit y true j := by
        intro h; have := h ⟨w, Nat.lt_succ_self w⟩
        simp [snocBit, hxw] at this
      rw [ite_eq_left_of_eq_true _ _ (eq_true hpre), ite_eq_left_of_eq_true _ _ (eq_true hf),
        ite_eq_right_of_eq_false _ _ (eq_false ht), add_zero]
    · have hf : ¬∀ j : Fin (w + 1), x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩ = snocBit y false j := by
        intro h; have := h ⟨w, Nat.lt_succ_self w⟩
        simp [snocBit, hxw] at this
      have ht : ∀ j : Fin (w + 1), x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩ = snocBit y true j := by
        intro j; simp only [snocBit]; split_ifs with hj
        · exact hpre ⟨j.1, hj⟩
        · have : j.1 = w := by omega
          simpa [this] using hxw
      rw [ite_eq_left_of_eq_true _ _ (eq_true hpre), ite_eq_right_of_eq_false _ _ (eq_false hf),
        ite_eq_left_of_eq_true _ _ (eq_true ht), zero_add]
  · have hnf : ¬∀ j : Fin (w + 1), x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩ = snocBit y false j := by
      intro h; apply hpre; intro j
      have := h ⟨j.1, Nat.lt_succ_of_lt j.2⟩; simpa [snocBit, j.2] using this
    have hnt : ¬∀ j : Fin (w + 1), x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩ = snocBit y true j := by
      intro h; apply hpre; intro j
      have := h ⟨j.1, Nat.lt_succ_of_lt j.2⟩; simpa [snocBit, j.2] using this
    simp [hpre, hnf, hnt]

/-- Rotation angle `θ_y = arccos(√(p_{y0} / p_y))` at level `w < n` (`main.tex:298`). -/
noncomputable def treeAngle {n w : ℕ} (ψ : Qubits n) (hw : w + 1 ≤ n) (y : Fin w → Bool) : ℝ :=
  if prefixProb ψ (Nat.le_of_succ_le hw) y = 0 then 0
  else Real.arccos (Real.sqrt (prefixProb ψ hw (snocBit y false) /
    prefixProb ψ (Nat.le_of_succ_le hw) y))

theorem sqrt_prefixProb_mul_cos_treeAngle {n w : ℕ} (ψ : Qubits n) (hw : w + 1 ≤ n)
    (y : Fin w → Bool) :
    Real.sqrt (prefixProb ψ (Nat.le_of_succ_le hw) y) * Real.cos (treeAngle ψ hw y) =
      Real.sqrt (prefixProb ψ hw (snocBit y false)) := by
  set p := prefixProb ψ (Nat.le_of_succ_le hw) y
  set p0 := prefixProb ψ hw (snocBit y false)
  set p1 := prefixProb ψ hw (snocBit y true)
  have hp0 : 0 ≤ p0 := prefixProb_nonneg ψ hw _
  have hp1 : 0 ≤ p1 := prefixProb_nonneg ψ hw _
  have hsp : p0 + p1 = p := prefixProb_split ψ hw y
  by_cases hp : p = 0
  · have hp00 : p0 = 0 := by linarith
    simp [treeAngle, p, p0, hp, hp00]
  · have hp_pos : 0 < p := lt_of_le_of_ne (by linarith) (Ne.symm hp)
    have hdiv_le : p0 / p ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
    have hsq_le : Real.sqrt (p0 / p) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hdiv_le
    simp only [treeAngle, p, p0, hp, ↓reduceIte]
    rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg (p0 / p)]) hsq_le,
      Real.sqrt_div hp0, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp_pos).ne']

theorem sqrt_prefixProb_mul_sin_treeAngle {n w : ℕ} (ψ : Qubits n) (hw : w + 1 ≤ n)
    (y : Fin w → Bool) :
    Real.sqrt (prefixProb ψ (Nat.le_of_succ_le hw) y) * Real.sin (treeAngle ψ hw y) =
      Real.sqrt (prefixProb ψ hw (snocBit y true)) := by
  set p := prefixProb ψ (Nat.le_of_succ_le hw) y
  set p0 := prefixProb ψ hw (snocBit y false)
  set p1 := prefixProb ψ hw (snocBit y true)
  have hp0 : 0 ≤ p0 := prefixProb_nonneg ψ hw _
  have hp1 : 0 ≤ p1 := prefixProb_nonneg ψ hw _
  have hsp : p0 + p1 = p := prefixProb_split ψ hw y
  by_cases hp : p = 0
  · have hp10 : p1 = 0 := by linarith
    simp [treeAngle, p, p1, hp, hp10]
  · have hp_pos : 0 < p := lt_of_le_of_ne (by linarith) (Ne.symm hp)
    simp only [treeAngle, p, hp, ↓reduceIte]
    rw [Real.sin_arccos, Real.sq_sqrt (div_nonneg hp0 hp_pos.le)]
    have hsub : 1 - p0 / p = p1 / p := by field_simp [hp_pos.ne']; linarith
    rw [hsub, Real.sqrt_div hp1, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp_pos).ne']

/-- Intermediate tree state `|ψ_w⟩ = ∑_{y ∈ {0,1}^w} √p_y |y⟩|0^{n-w}⟩` (`main.tex:308`). -/
noncomputable def treeState {n : ℕ} (ψ : Qubits n) (w : ℕ) (hw : w ≤ n) : Qubits n :=
  WithLp.toLp 2 fun x ↦
    if ∀ j : Fin n, w ≤ j.1 → x j = false then
      (Real.sqrt (prefixProb ψ hw (fun j : Fin w ↦ x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩)) : ℂ)
    else 0

theorem treeState_apply {n : ℕ} (ψ : Qubits n) (w : ℕ) (hw : w ≤ n) (x : Fin n → Bool) :
    (treeState ψ w hw).ofLp x =
      if ∀ j : Fin n, w ≤ j.1 → x j = false then
        (Real.sqrt (prefixProb ψ hw (fun j : Fin w ↦ x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩)) : ℂ)
      else 0 := by rfl

theorem treeState_zero {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    treeState ψ 0 (Nat.zero_le n) = ket (fun _ ↦ false) := by
  ext x
  rw [treeState_apply, ket_apply]
  have hiff : (∀ j : Fin n, 0 ≤ j.1 → x j = false) ↔ x = fun _ ↦ false := by
    constructor
    · intro h; funext j; exact h j (Nat.zero_le _)
    · rintro rfl _ _; rfl
  rw [if_congr hiff rfl rfl]
  split_ifs
  · rw [prefixProb_zero, hψ, one_pow, Real.sqrt_one, Complex.ofReal_one]
  · rfl

theorem treeState_norm_sq {n : ℕ} (ψ : Qubits n) (w : ℕ) (hw : w ≤ n) :
    ‖treeState ψ w hw‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  set S : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦ ∀ j : Fin n, w ≤ j.1 → x j = false
  have hsumS : ∑ x : Fin n → Bool, ‖(treeState ψ w hw).ofLp x‖ ^ 2 =
      ∑ x ∈ S, prefixProb ψ hw (fun j : Fin w ↦ x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hcond := (Finset.mem_filter.mp hx).2
      rw [treeState_apply, ite_eq_left_of_eq_true _ _ (eq_true hcond), Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (prefixProb_nonneg ψ hw _)]
    · intro x _ hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [treeState_apply, ite_eq_right_of_eq_false _ _ (eq_false hx)]; simp
  rw [hsumS]
  have hbij : ∑ x ∈ S, prefixProb ψ hw (fun j : Fin w ↦ x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩) =
      ∑ y : Fin w → Bool, prefixProb ψ hw y := by
    refine Finset.sum_bij (fun x _ j ↦ x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro x₁ hx₁ x₂ hx₂ heq
      funext j
      by_cases hj : j.1 < w
      · exact congrFun heq ⟨j.1, hj⟩
      · exact ((Finset.mem_filter.mp hx₁).2 j (by omega)).trans
          ((Finset.mem_filter.mp hx₂).2 j (by omega)).symm
    · intro y _
      refine ⟨fun j ↦ if h : j.1 < w then y ⟨j.1, h⟩ else false, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj; simp [show ¬(j.1 < w) by omega]
      · funext j; simp [j.2]
  rw [hbij]
  simp only [prefixProb]
  rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (fun j : Fin w ↦ x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩)]
  · simp
  · intro y _ hy
    have hne : ¬∀ j : Fin w, x ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩ = y j :=
      fun h ↦ hy (funext fun j ↦ (h j).symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Final phase angle `φ_x = arg(ψ_x)` (`main.tex:320`). -/
noncomputable def finalPhase {n : ℕ} (ψ : Qubits n) (x : Fin n → Bool) : ℝ :=
  Complex.arg (ψ.ofLp x)

theorem treeState_full_mul_exp_finalPhase {n : ℕ} (ψ : Qubits n) (x : Fin n → Bool) :
    (treeState ψ n le_rfl).ofLp x * Complex.exp (Complex.I * (finalPhase ψ x : ℂ)) =
      ψ.ofLp x := by
  rw [treeState_apply]
  have hcond : ∀ j : Fin n, n ≤ j.1 → x j = false := fun j hj ↦ absurd hj (not_le_of_gt j.2)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), prefixProb_full,
    Real.sqrt_sq (norm_nonneg _), finalPhase, mul_comm Complex.I]
  exact Complex.norm_mul_exp_arg_mul_I (ψ.ofLp x)


end Papers.arxiv_1812_00954
