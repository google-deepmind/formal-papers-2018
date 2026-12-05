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


public import Papers.arxiv_1812_00954.PhaseMux
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Catalyst Pure Quantum State Preparation Circuit

This module constructs the unified register layout and `n + 1`-stage catalyst state-preparation
circuit `statePrepCatalyst` from Low, Kliuchnikov, and Schaeffer (`arXiv:1812.00954`,
`main.tex:295-336`, Appendix D `main.tex:653-775`), proving its exact T-count bound and `L²`
approximation error `≤ 2π(n + 1) / 2^b` on arbitrary entangled dirty states.

## Main definitions

* `spTotalQubits`, `spCleanAnc`, `spEmbedFourier`, `spEmbedClean`: unified register layout and
  embeddings.
* `statePrepCatalyst`: unified `n`-level state-preparation circuit with catalyst `|ℱ_b⟩` and
  arbitrary level-by-level dirty-qubit schedule `ls : Fin (n + 1) → ℕ`.

## Main results

* `statePrepCatalyst_tCount_le`: exact T-count upper bound in terms of the schedule `ls`.
* `statePrepCatalyst_error_le`: `L²` preparation error `≤ 2π(n + 1) / 2^b` with zero global phase.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex
open scoped BigOperators

/-! ### Unified register layout and catalyst state-preparation circuit -/

/-- Total qubits for `n`-qubit state preparation with `b`-bit phase precision and `b * 2^lMax`
dirty qubits:
- `0 .. n - 1`: `n` system qubits
- `n`: `1` clean flag qubit (doubles as the 1 reusable ancilla of `fourierState_approx_synthesis`)
- `n + 1 .. n + b`: `b` Fourier gradient qubits `|ℱ_b⟩`
- `n + b + 1 .. n + 2b`: `b` clean angle buffer qubits
- `n + 2b + 1 .. n + 3b`: `b` clean carry qubits
- `n + 3b + 1 .. 2n + 3b`: `n` clean `Select` ancillas
- `2n + 3b + 1 .. 2n + 3b + b * 2^lMax`: `b * 2^lMax` dirty qubits. -/
@[expose] def spTotalQubits (n b lMax : ℕ) : ℕ :=
  n + (3 * b + n + 1) + b * 2 ^ lMax

theorem spTotalQubits_eq (n b lMax : ℕ) :
    spTotalQubits n b lMax = n + (3 * b + n + 1) + b * 2 ^ lMax := rfl

/-- Clean ancilla count `3b + n + 1` of the state-preparation layout. -/
@[expose] def spCleanAnc (n b : ℕ) : ℕ := 3 * b + n + 1

theorem spCleanAnc_eq (n b : ℕ) : spCleanAnc n b = 3 * b + n + 1 := rfl

/-- `j`-th target system wire (`0..n-1`) in the pure state-preparation layout. -/
@[expose] def spSysWire {n b lMax : ℕ} (j : Fin n) : Fin (spTotalQubits n b lMax) :=
  ⟨j.1, by simp only [spTotalQubits]; omega⟩

theorem spSysWire_val {n b lMax : ℕ} (j : Fin n) :
    (spSysWire (b := b) (lMax := lMax) j).1 = j.1 := rfl

/-- Clean auxiliary flag wire (`n`) used by the final phase-multiplexer layer. -/
@[expose] def spFlagWire {n b lMax : ℕ} : Fin (spTotalQubits n b lMax) :=
  ⟨n, by simp only [spTotalQubits]; omega⟩

theorem spFlagWire_val {n b lMax : ℕ} :
    (spFlagWire (n := n) (b := b) (lMax := lMax)).1 = n := rfl

/-- `j`-th phase-gradient catalyst wire (`n+1..n+b`) holding `|ℱ_b⟩`. -/
@[expose] def spGradWire {n b lMax : ℕ} (j : Fin b) : Fin (spTotalQubits n b lMax) :=
  ⟨n + 1 + j.1, by simp only [spTotalQubits]; omega⟩

theorem spGradWire_val {n b lMax : ℕ} (j : Fin b) :
    (spGradWire (n := n) (lMax := lMax) j).1 = n + 1 + j.1 := rfl

/-- `j`-th clean angle output wire (`n+1+b..n+2b`) for `SelectSwap` angle lookup. -/
@[expose] def spAngWire {n b lMax : ℕ} (j : Fin b) : Fin (spTotalQubits n b lMax) :=
  ⟨n + 1 + b + j.1, by simp only [spTotalQubits]; omega⟩

theorem spAngWire_val {n b lMax : ℕ} (j : Fin b) :
    (spAngWire (n := n) (lMax := lMax) j).1 = n + 1 + b + j.1 := rfl

/-- `j`-th clean carry ancilla wire (`n+1+2b..n+3b`) for the modular phase adder. -/
@[expose] def spCarryWire {n b lMax : ℕ} (j : Fin b) : Fin (spTotalQubits n b lMax) :=
  ⟨n + 1 + 2 * b + j.1, by simp only [spTotalQubits]; omega⟩

theorem spCarryWire_val {n b lMax : ℕ} (j : Fin b) :
    (spCarryWire (n := n) (lMax := lMax) j).1 = n + 1 + 2 * b + j.1 := rfl

/-- `j`-th clean `SelectSwap` unary-iteration ancilla wire (`n+1+3b..2n+3b`). -/
@[expose] def spSelAncWire {n b lMax : ℕ} (j : Fin n) : Fin (spTotalQubits n b lMax) :=
  ⟨n + 1 + 3 * b + j.1, by simp only [spTotalQubits]; omega⟩

theorem spSelAncWire_val {n b lMax : ℕ} (j : Fin n) :
    (spSelAncWire (b := b) (lMax := lMax) j).1 = n + 1 + 3 * b + j.1 := rfl

/-- `(r, i)`-th dirty ancilla wire in bank `r < 2^lMax`, bit `i < b`. -/
@[expose] def spDirtyWire {n b lMax : ℕ} (r : Fin (2 ^ lMax)) (i : Fin b) :
    Fin (spTotalQubits n b lMax) :=
  ⟨2 * n + 3 * b + 1 + (r.1 * b + i.1), by
    simp only [spTotalQubits]
    have hmul : r.1 * b + i.1 < b * 2 ^ lMax := by
      calc r.1 * b + i.1 < r.1 * b + b := Nat.add_lt_add_left i.2 _
        _ = (r.1 + 1) * b := by ring
        _ ≤ 2 ^ lMax * b := Nat.mul_le_mul_right b r.2
        _ = b * 2 ^ lMax := mul_comm _ _
    omega⟩

theorem spDirtyWire_inj {n b lMax : ℕ} (r₁ : Fin (2 ^ lMax)) (i₁ : Fin b)
    (r₂ : Fin (2 ^ lMax)) (i₂ : Fin b)
    (h : spDirtyWire (n := n) r₁ i₁ = spDirtyWire r₂ i₂) : r₁ = r₂ ∧ i₁ = i₂ := by
  have hv := congrArg Fin.val h
  simp only [spDirtyWire] at hv
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.2
  have heq : r₁.1 * b + i₁.1 = r₂.1 * b + i₂.1 := by omega
  have hr : r₁ = r₂ := Fin.ext (by
    have hd := congrArg (· / b) heq
    rw [Nat.add_comm (r₁.1 * b), Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt i₁.2, zero_add,
      Nat.add_comm (r₂.1 * b), Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt i₂.2, zero_add] at hd
    exact hd)
  subst hr
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Construct `PhaseMuxWires` for level `w ≤ n` (`target = spSysWire w` if `w < n`, or `spFlagWire`
if `w = n`) with dirty parameter `l ≤ min w lMax`. -/
@[expose] def spLevelWires {n b lMax : ℕ} (w l : ℕ) (hw : w ≤ n) (hl : l ≤ w) (hlM : l ≤ lMax)
    (z : Fin (spTotalQubits n b lMax))
    (hz_sys : ∀ j : Fin w, z ≠ spSysWire ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩)
    (hz_rest : ∀ q : Fin (spTotalQubits n b lMax), n + 1 ≤ q.1 → z ≠ q) :
    PhaseMuxWires (spTotalQubits n b lMax) w l b hl where
  sel := {
    idx := fun j ↦ spSysWire ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩
    out := spAngWire
    anc := fun j ↦ spSelAncWire ⟨j.1, by omega⟩
    dirty := fun r i ↦
      spDirtyWire ⟨r.1, lt_of_lt_of_le r.2 (Nat.pow_le_pow_right (by norm_num) hlM)⟩ i
    injIdx := fun a c h ↦ Fin.ext (by
      have := congrArg Fin.val h; simp only [spSysWire] at this; exact this)
    injOut := fun a c h ↦ Fin.ext (by have := congrArg Fin.val h; simp [spAngWire] at this; omega)
    injAnc := fun a c h ↦ Fin.ext (by
      have := congrArg Fin.val h; simp [spSelAncWire] at this; omega)
    injDirty := fun r₁ i₁ r₂ i₂ h ↦ by
      obtain ⟨hr, hi⟩ := spDirtyWire_inj _ i₁ _ i₂ h
      exact ⟨Fin.ext (by simpa using congrArg Fin.val hr), hi⟩
    disjIdxOut := fun a c h ↦ by
      have := congrArg Fin.val h; simp [spSysWire, spAngWire] at this; omega
    disjIdxAnc := fun a c h ↦ by
      have := congrArg Fin.val h; simp [spSysWire, spSelAncWire] at this; omega
    disjIdxDirty := fun a r i h ↦ by
      have := congrArg Fin.val h; simp [spSysWire, spDirtyWire] at this; omega
    disjAncOut := fun a c h ↦ by
      have := congrArg Fin.val h; simp [spSelAncWire, spAngWire] at this; omega
    disjOutDirty := fun a r i h ↦ by
      have := congrArg Fin.val h; simp [spAngWire, spDirtyWire] at this; omega
    disjAncDirty := fun a r i h ↦ by
      have := congrArg Fin.val h; simp [spSelAncWire, spDirtyWire] at this; omega
  }
  grad := spGradWire
  carry := spCarryWire
  z := z
  injGrad := fun a c h ↦ Fin.ext (by have := congrArg Fin.val h; simp [spGradWire] at this; omega)
  injCarry := fun a c h ↦ Fin.ext (by have := congrArg Fin.val h; simp [spCarryWire] at this; omega)
  disjGradCarry := fun a c h ↦ by
    have := congrArg Fin.val h; simp [spGradWire, spCarryWire] at this; omega
  disjOutGrad := fun a c h ↦ by
    have := congrArg Fin.val h; simp [spAngWire, spGradWire] at this; omega
  disjOutCarry := fun a c h ↦ by
    have := congrArg Fin.val h; simp [spAngWire, spCarryWire] at this; omega
  disjIdxGrad := fun a c h ↦ by
    have := congrArg Fin.val h; simp [spSysWire, spGradWire] at this; omega
  disjIdxCarry := fun a c h ↦ by
    have := congrArg Fin.val h; simp [spSysWire, spCarryWire] at this; omega
  disjAncGrad := fun a c h ↦ by
    have := congrArg Fin.val h; simp [spSelAncWire, spGradWire] at this; omega
  disjAncCarry := fun a c h ↦ by
    have := congrArg Fin.val h; simp [spSelAncWire, spCarryWire] at this; omega
  disjDirtyGrad := fun r i j h ↦ by
    have := congrArg Fin.val h; simp [spDirtyWire, spGradWire] at this; omega
  disjDirtyCarry := fun r i j h ↦ by
    have := congrArg Fin.val h; simp [spDirtyWire, spCarryWire] at this; omega
  zNeIdx := hz_sys
  zNeOut := fun i ↦ hz_rest (spAngWire i) (by simp [spAngWire]; omega)
  zNeAnc := fun i ↦ hz_rest (spSelAncWire ⟨i.1, by omega⟩) (by simp [spSelAncWire]; omega)
  zNeDirty := fun r i ↦ hz_rest (spDirtyWire _ i) (by simp [spDirtyWire]; omega)
  zNeGrad := fun i ↦ hz_rest (spGradWire i) (by simp [spGradWire])
  zNeCarry := fun i ↦ hz_rest (spCarryWire i) (by simp [spCarryWire]; omega)

/-- Embedding `(ψ_sys, |ℱ_b⟩, |0^{clean}⟩, φ_dirty)` into `Qubits (spTotalQubits n b lMax)`. -/
@[expose] noncomputable def spEmbedFourier {n b lMax : ℕ} (ψ : Qubits n)
    (φ : Qubits (b * 2 ^ lMax)) : Qubits (spTotalQubits n b lMax) :=
  WithLp.toLp 2 fun x ↦
    if x spFlagWire = false ∧ (∀ j : Fin b, x (spAngWire j) = false) ∧
        (∀ j : Fin b, x (spCarryWire j) = false) ∧ (∀ j : Fin n, x (spSelAncWire j) = false) then
      ψ.ofLp (fun j ↦ x (spSysWire j)) *
        (fourierState b).ofLp (fun j ↦ x (spGradWire j)) *
        φ.ofLp (fun k ↦ x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits]; omega⟩)
    else 0

theorem spEmbedFourier_apply {n b lMax : ℕ} (ψ : Qubits n)
    (φ : Qubits (b * 2 ^ lMax)) (x : Fin (spTotalQubits n b lMax) → Bool) :
    (spEmbedFourier ψ φ).ofLp x =
      if x spFlagWire = false ∧ (∀ j : Fin b, x (spAngWire j) = false) ∧
          (∀ j : Fin b, x (spCarryWire j) = false) ∧
          (∀ j : Fin n, x (spSelAncWire j) = false) then
        ψ.ofLp (fun j ↦ x (spSysWire j)) *
          (fourierState b).ofLp (fun j ↦ x (spGradWire j)) *
          φ.ofLp (fun k ↦ x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits]; omega⟩)
      else 0 := rfl

/-- Embedding `(ψ_sys, |0^{3b+n+1}⟩, φ_dirty)` into `Qubits (spTotalQubits n b lMax)` with all
`3b + n + 1` clean ancillas in `|0⟩`. -/
@[expose] noncomputable def spEmbedClean {n b lMax : ℕ} (ψ : Qubits n)
    (φ : Qubits (b * 2 ^ lMax)) : Qubits (spTotalQubits n b lMax) :=
  WithLp.toLp 2 fun x ↦
    if ∀ j : Fin (spCleanAnc n b), x ⟨n + j.1, by simp only [spTotalQubits, spCleanAnc]; omega⟩ =
        false then
      ψ.ofLp (fun j ↦ x (spSysWire j)) *
        φ.ofLp (fun k ↦ x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits]; omega⟩)
    else 0

theorem spEmbedClean_apply {n b lMax : ℕ} (ψ : Qubits n)
    (φ : Qubits (b * 2 ^ lMax)) (x : Fin (spTotalQubits n b lMax) → Bool) :
    (spEmbedClean ψ φ).ofLp x =
      if ∀ j : Fin (spCleanAnc n b),
          x ⟨n + j.1, by simp only [spTotalQubits, spCleanAnc]; omega⟩ = false then
        ψ.ofLp (fun j ↦ x (spSysWire j)) *
          φ.ofLp (fun k ↦ x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits]; omega⟩)
      else 0 := rfl

/-- Computational basis assignment with system bits `xs`, zero clean ancillas, and dirty `xd`. -/
@[expose] def spBasisState {n b lMax : ℕ} (xs : Fin n → Bool) (xd : Fin (b * 2 ^ lMax) → Bool) :
    Fin (spTotalQubits n b lMax) → Bool :=
  fun q ↦
    if h1 : q.1 < n then xs ⟨q.1, h1⟩
    else if h2 : 2 * n + 3 * b + 1 ≤ q.1 then
      xd ⟨q.1 - (2 * n + 3 * b + 1), by have := q.2; simp only [spTotalQubits] at this; omega⟩
    else false

theorem spBasisState_apply {n b lMax : ℕ} (xs : Fin n → Bool) (xd : Fin (b * 2 ^ lMax) → Bool)
    (q : Fin (spTotalQubits n b lMax)) :
    spBasisState xs xd q =
      if h1 : q.1 < n then xs ⟨q.1, h1⟩
      else if h2 : 2 * n + 3 * b + 1 ≤ q.1 then
        xd ⟨q.1 - (2 * n + 3 * b + 1), by have := q.2; simp only [spTotalQubits] at this; omega⟩
      else false := rfl

theorem spEmbedFourier_eq_sum {n b lMax : ℕ} (ψ : Qubits n)
    (φ : Qubits (b * 2 ^ lMax)) :
    spEmbedFourier ψ φ =
      ∑ xs : Fin n → Bool, ∑ xd : Fin (b * 2 ^ lMax) → Bool,
        (ψ.ofLp xs * φ.ofLp xd) • fourierOnReg spGradWire (spBasisState xs xd) := by
  ext x
  simp only [spEmbedFourier, fourierOnReg_eq_sum, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
  set cond : Prop := x spFlagWire = false ∧ (∀ j : Fin b, x (spAngWire j) = false) ∧
    (∀ j : Fin b, x (spCarryWire j) = false) ∧ (∀ j : Fin n, x (spSelAncWire j) = false)
  let xs₀ : Fin n → Bool := fun j ↦ x (spSysWire j)
  let xd₀ : Fin (b * 2 ^ lMax) → Bool :=
    fun k ↦ x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits]; omega⟩
  let yg₀ : Fin b → Bool := fun j ↦ x (spGradWire j)
  have hmatch : ∀ xs xd y,
      (x = fun q ↦ if h : ∃ j : Fin b, spGradWire j = q then y h.choose else spBasisState xs xd q) ↔
      (cond ∧ xs = xs₀ ∧ xd = xd₀ ∧ y = yg₀) := by
    intro xs xd y
    constructor
    · intro h
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · have := congrFun h spFlagWire
        have hn : ¬∃ j : Fin b,
            spGradWire (n := n) (lMax := lMax) j = spFlagWire := fun ⟨j, hj⟩ ↦ by
          have := congrArg Fin.val hj; simp [spGradWire, spFlagWire] at this; omega
        rw [dite_eq_right hn] at this
        simp only [spBasisState] at this
        rw [dite_eq_right (by simp [spFlagWire] :
              ¬((spFlagWire (n := n) (b := b) (lMax := lMax)).1 < n)),
          dite_eq_right (by simp [spFlagWire]; omega)] at this
        exact this
      · intro j; have := congrFun h (spAngWire j)
        have hn : ¬∃ i : Fin b,
            spGradWire (n := n) (lMax := lMax) i = spAngWire j := fun ⟨i, hi⟩ ↦ by
          have := congrArg Fin.val hi; simp [spGradWire, spAngWire] at this; omega
        rw [dite_eq_right hn] at this; simp only [spBasisState] at this
        rw [dite_eq_right (by simp [spAngWire]; omega :
              ¬((spAngWire (n := n) (b := b) (lMax := lMax) j).1 < n)),
          dite_eq_right (by simp [spAngWire]; omega)] at this
        exact this
      · intro j; have := congrFun h (spCarryWire j)
        have hn : ¬∃ i : Fin b,
            spGradWire (n := n) (lMax := lMax) i = spCarryWire j := fun ⟨i, hi⟩ ↦ by
          have := congrArg Fin.val hi; simp [spGradWire, spCarryWire] at this; omega
        rw [dite_eq_right hn] at this; simp only [spBasisState] at this
        rw [dite_eq_right (by simp [spCarryWire]; omega :
              ¬((spCarryWire (n := n) (b := b) (lMax := lMax) j).1 < n)),
          dite_eq_right (by simp [spCarryWire]; omega)] at this
        exact this
      · intro j; have := congrFun h (spSelAncWire j)
        have hn : ¬∃ i : Fin b,
            spGradWire (n := n) (lMax := lMax) i = spSelAncWire j := fun ⟨i, hi⟩ ↦ by
          have := congrArg Fin.val hi; simp [spGradWire, spSelAncWire] at this; omega
        rw [dite_eq_right hn] at this; simp only [spBasisState] at this
        rw [dite_eq_right (by simp [spSelAncWire]; omega :
              ¬((spSelAncWire (n := n) (b := b) (lMax := lMax) j).1 < n)),
          dite_eq_right (by simp [spSelAncWire]; omega)] at this
        exact this
      · funext j; have := congrFun h (spSysWire j)
        have hn : ¬∃ i : Fin b,
            spGradWire (n := n) (lMax := lMax) i = spSysWire j := fun ⟨i, hi⟩ ↦ by
          have := congrArg Fin.val hi; simp [spGradWire, spSysWire] at this; omega
        rw [dite_eq_right hn] at this; simp only [spBasisState] at this
        rw [dite_eq_left (by simp [spSysWire] :
              (spSysWire (n := n) (b := b) (lMax := lMax) j).1 < n)] at this
        exact this.symm
      · funext k
        let qk : Fin (spTotalQubits n b lMax) :=
          ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits]; omega⟩
        have := congrFun h qk
        have hn : ¬∃ i : Fin b, spGradWire i = qk := fun ⟨i, hi⟩ ↦ by
          have := congrArg Fin.val hi; simp [spGradWire, qk] at this; omega
        have hlt1 : ¬(qk.1 < n) := by simp [qk]; omega
        have hge2 : 2 * n + 3 * b + 1 ≤ qk.1 := by simp [qk]
        simp only [hn, ↓reduceDIte, spBasisState, hlt1, hge2] at this
        have hsub : (⟨qk.1 - (2 * n + 3 * b + 1), by
            have := qk.2; simp only [spTotalQubits] at this; omega⟩ : Fin (b * 2 ^ lMax)) = k :=
          Fin.ext (by simp [qk])
        rw [hsub] at this; exact this.symm
      · funext j; have := congrFun h (spGradWire j)
        have hex : ∃ i : Fin b, spGradWire (n := n) (lMax := lMax) i = spGradWire j := ⟨j, rfl⟩
        have hc : hex.choose = j := Fin.ext (by
          have hval : n + 1 + hex.choose.1 = n + 1 + j.1 := congrArg Fin.val hex.choose_spec
          omega)
        rw [dite_eq_left hex, hc] at this; exact this.symm
    · rintro ⟨⟨hf, ha, hc, hs⟩, rfl, rfl, rfl⟩
      funext q
      by_cases hqg : ∃ j : Fin b, spGradWire j = q
      · obtain ⟨j, rfl⟩ := hqg
        have hex : ∃ i : Fin b, spGradWire (n := n) (lMax := lMax) i = spGradWire j := ⟨j, rfl⟩
        have hch : hex.choose = j := Fin.ext (by
          have hval : n + 1 + hex.choose.1 = n + 1 + j.1 := congrArg Fin.val hex.choose_spec
          omega)
        rw [dite_eq_left hex, hch]
      · simp only [hqg, ↓reduceDIte, spBasisState]
        by_cases h1 : q.1 < n
        · simp [h1, xs₀, spSysWire]
        · by_cases h2 : 2 * n + 3 * b + 1 ≤ q.1
          · simp only [h1, h2, ↓reduceDIte, xd₀]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · simp only [h1, h2, ↓reduceDIte]
            by_cases hqn : q.1 = n
            · exact (show q = spFlagWire from Fin.ext hqn) ▸ hf
            · by_cases hqb1 : q.1 < n + 1 + b
              · exfalso; apply hqg
                exact ⟨⟨q.1 - (n + 1), by omega⟩, Fin.ext (by simp [spGradWire]; omega)⟩
              · by_cases hqb2 : q.1 < n + 1 + 2 * b
                · exact (show q = spAngWire ⟨q.1 - (n + 1 + b), by omega⟩ from
                    Fin.ext (by simp [spAngWire]; omega)) ▸ ha _
                · by_cases hqb3 : q.1 < n + 1 + 3 * b
                  · exact (show q = spCarryWire ⟨q.1 - (n + 1 + 2 * b), by omega⟩ from
                      Fin.ext (by simp [spCarryWire]; omega)) ▸ hc _
                  · exact (show q = spSelAncWire ⟨q.1 - (n + 1 + 3 * b), by omega⟩ from
                      Fin.ext (by simp [spSelAncWire]; omega)) ▸ hs _
  by_cases hcond : cond
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    rw [Finset.sum_eq_single xs₀]
    · rw [Finset.sum_eq_single xd₀]
      · rw [Finset.sum_eq_single yg₀]
        · have heq := (hmatch xs₀ xd₀ yg₀).mpr ⟨hcond, rfl, rfl, rfl⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true heq), mul_one]
          simp only [xs₀, xd₀, yg₀]; ring
        · intro y _ hy
          have hne := fun h ↦ hy ((hmatch xs₀ xd₀ y).mp h).2.2.2
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro xd _ hxd
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ ?_)
        have hne := fun h ↦ hxd ((hmatch xs₀ xd y).mp h).2.2.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro xs _ hxs
      refine Finset.sum_eq_zero fun xd _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ ?_)
      have hne := fun h ↦ hxs ((hmatch xs xd y).mp h).2.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    symm
    refine Finset.sum_eq_zero fun xs _ ↦ Finset.sum_eq_zero fun xd _ ↦
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ ?_)
    have hne := fun h ↦ hcond ((hmatch xs xd y).mp h).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]

theorem norm_spEmbedFourier {n b lMax : ℕ} (ψ : Qubits n)
    (φ : Qubits (b * 2 ^ lMax)) :
    ‖spEmbedFourier ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖spEmbedFourier ψ φ‖ ^ 2 = ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    set S : Finset (Fin (spTotalQubits n b lMax) → Bool) := Finset.univ.filter fun x ↦
      x spFlagWire = false ∧ (∀ j : Fin b, x (spAngWire j) = false) ∧
      (∀ j : Fin b, x (spCarryWire j) = false) ∧ (∀ j : Fin n, x (spSelAncWire j) = false)
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · have hbij : ∑ x ∈ S, ‖(spEmbedFourier ψ φ).ofLp x‖ ^ 2 =
          ∑ t : (Fin n → Bool) × (Fin b → Bool) × (Fin (b * 2 ^ lMax) → Bool),
            ‖ψ.ofLp t.1‖ ^ 2 * ‖(fourierState b).ofLp t.2.1‖ ^ 2 * ‖φ.ofLp t.2.2‖ ^ 2 := by
        refine Finset.sum_bij (fun x _ ↦
            (fun j ↦ x (spSysWire j), fun j ↦ x (spGradWire j),
             fun k ↦ x ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits]; omega⟩))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          have ⟨hs, hrest⟩ := Prod.mk.inj heq
          obtain ⟨hg, hd⟩ := Prod.mk.inj hrest
          funext q
          by_cases hqn : q.1 < n
          · exact congrFun hs ⟨q.1, hqn⟩
          · by_cases hqf : q.1 = n
            · exact ((show q = spFlagWire from Fin.ext hqf) ▸ h1.1).trans
                ((show q = spFlagWire from Fin.ext hqf) ▸ h2.1).symm
            · by_cases hqg : q.1 < n + 1 + b
              · have := congrFun hg ⟨q.1 - (n + 1), by omega⟩
                have hq_eq : spGradWire ⟨q.1 - (n + 1), by omega⟩ = q :=
                  Fin.ext (by simp [spGradWire]; omega)
                rwa [hq_eq] at this
              · by_cases hqa : q.1 < n + 1 + 2 * b
                · have hq_eq : spAngWire ⟨q.1 - (n + 1 + b), by omega⟩ = q :=
                    Fin.ext (by simp [spAngWire]; omega)
                  rw [← hq_eq, h1.2.1, h2.2.1]
                · by_cases hqc : q.1 < n + 1 + 3 * b
                  · have hq_eq : spCarryWire ⟨q.1 - (n + 1 + 2 * b), by omega⟩ = q :=
                      Fin.ext (by simp [spCarryWire]; omega)
                    rw [← hq_eq, h1.2.2.1, h2.2.2.1]
                  · by_cases hqs : q.1 < 2 * n + 3 * b + 1
                    · have hq_eq : spSelAncWire ⟨q.1 - (n + 1 + 3 * b), by omega⟩ = q :=
                        Fin.ext (by simp [spSelAncWire]; omega)
                      rw [← hq_eq, h1.2.2.2, h2.2.2.2]
                    · have hlt : q.1 - (2 * n + 3 * b + 1) < b * 2 ^ lMax := by
                        have := q.2; simp only [spTotalQubits] at this; omega
                      have := congrFun hd ⟨q.1 - (2 * n + 3 * b + 1), hlt⟩
                      have hq_eq : (⟨2 * n + 3 * b + 1 + (q.1 - (2 * n + 3 * b + 1)), by
                          simp only [spTotalQubits]; omega⟩ : Fin (spTotalQubits n b lMax)) = q :=
                        Fin.ext (by dsimp only; omega)
                      rwa [hq_eq] at this
        · intro ⟨xs, yg, xd⟩ _
          refine ⟨fun q ↦ if h : ∃ j : Fin b, spGradWire j = q then yg h.choose
              else spBasisState xs xd q, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_, ?_, ?_⟩
            · have hn : ¬∃ j : Fin b,
                  spGradWire (n := n) (lMax := lMax) j = spFlagWire := fun ⟨j, hj⟩ ↦ by
                have := congrArg Fin.val hj; simp [spGradWire, spFlagWire] at this; omega
              rw [dite_eq_right hn]
              simp only [spBasisState]
              rw [dite_eq_right (by simp [spFlagWire] :
                    ¬((spFlagWire (n := n) (b := b) (lMax := lMax)).1 < n)),
                dite_eq_right (by simp [spFlagWire]; omega)]
            · intro j; have hn : ¬∃ i : Fin b,
                  spGradWire (n := n) (lMax := lMax) i = spAngWire j := fun ⟨i, hi⟩ ↦ by
                have := congrArg Fin.val hi; simp [spGradWire, spAngWire] at this; omega
              rw [dite_eq_right hn]; simp only [spBasisState]
              rw [dite_eq_right (by simp [spAngWire]; omega :
                    ¬((spAngWire (n := n) (b := b) (lMax := lMax) j).1 < n)),
                dite_eq_right (by simp [spAngWire]; omega)]
            · intro j; have hn : ¬∃ i : Fin b,
                  spGradWire (n := n) (lMax := lMax) i = spCarryWire j := fun ⟨i, hi⟩ ↦ by
                have := congrArg Fin.val hi; simp [spGradWire, spCarryWire] at this; omega
              rw [dite_eq_right hn]; simp only [spBasisState]
              rw [dite_eq_right (by simp [spCarryWire]; omega :
                    ¬((spCarryWire (n := n) (b := b) (lMax := lMax) j).1 < n)),
                dite_eq_right (by simp [spCarryWire]; omega)]
            · intro j; have hn : ¬∃ i : Fin b,
                  spGradWire (n := n) (lMax := lMax) i = spSelAncWire j := fun ⟨i, hi⟩ ↦ by
                have := congrArg Fin.val hi; simp [spGradWire, spSelAncWire] at this; omega
              rw [dite_eq_right hn]; simp only [spBasisState]
              rw [dite_eq_right (by simp [spSelAncWire]; omega :
                    ¬((spSelAncWire (n := n) (b := b) (lMax := lMax) j).1 < n)),
                dite_eq_right (by simp [spSelAncWire]; omega)]
          · refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · funext j
              dsimp only
              have hn : ¬∃ i : Fin b,
                  spGradWire (n := n) (lMax := lMax) i = spSysWire j := fun ⟨i, hi⟩ ↦ by
                have := congrArg Fin.val hi; simp [spGradWire, spSysWire] at this; omega
              rw [dite_eq_right hn]; simp only [spBasisState]
              rw [dite_eq_left (by simp [spSysWire] :
                    (spSysWire (n := n) (b := b) (lMax := lMax) j).1 < n)]
              rfl
            · funext j
              dsimp only
              have hex : ∃ i : Fin b, spGradWire (n := n) (lMax := lMax) i = spGradWire j :=
                ⟨j, rfl⟩
              have hc : hex.choose = j := Fin.ext (by
                have hval : n + 1 + hex.choose.1 = n + 1 + j.1 := congrArg Fin.val hex.choose_spec
                omega)
              rw [dite_eq_left hex, hc]
            · funext k
              have hn : ¬∃ i : Fin b, spGradWire (n := n) (lMax := lMax) i =
                  ⟨2 * n + 3 * b + 1 + k.1, by simp only [spTotalQubits]; omega⟩ := fun ⟨i, hi⟩ ↦ by
                have := congrArg Fin.val hi; simp [spGradWire] at this; omega
              have h1 : ¬(2 * n + 3 * b + 1 + k.1 < n) := by omega
              have h2 : 2 * n + 3 * b + 1 ≤ 2 * n + 3 * b + 1 + k.1 := by omega
              simp only [hn, ↓reduceDIte, spBasisState, h1, h2]
              congr 1; exact Fin.ext (by dsimp only; omega)
        · intro x hx
          have hcond := (Finset.mem_filter.mp hx).2
          dsimp only [spEmbedFourier]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          simp only [norm_mul, mul_pow]
      rw [hbij, Fintype.sum_prod_type]
      calc ∑ xs : Fin n → Bool,
              ∑ p : (Fin b → Bool) × (Fin (b * 2 ^ lMax) → Bool),
                ‖ψ.ofLp xs‖ ^ 2 * ‖(fourierState b).ofLp p.1‖ ^ 2 * ‖φ.ofLp p.2‖ ^ 2
          = ∑ xs : Fin n → Bool,
              ∑ yg : Fin b → Bool,
                ∑ xd : Fin (b * 2 ^ lMax) → Bool,
                  ‖ψ.ofLp xs‖ ^ 2 * ‖(fourierState b).ofLp yg‖ ^ 2 * ‖φ.ofLp xd‖ ^ 2 := by
            refine Finset.sum_congr rfl fun xs _ ↦ Fintype.sum_prod_type _
        _ = ∑ xs : Fin n → Bool,
              ∑ yg : Fin b → Bool,
                (‖ψ.ofLp xs‖ ^ 2 * ‖(fourierState b).ofLp yg‖ ^ 2) *
                  ∑ xd : Fin (b * 2 ^ lMax) → Bool, ‖φ.ofLp xd‖ ^ 2 := by
            refine Finset.sum_congr rfl fun xs _ ↦ Finset.sum_congr rfl fun yg _ ↦ ?_
            rw [← Finset.mul_sum]
        _ = ∑ xs : Fin n → Bool,
              (‖ψ.ofLp xs‖ ^ 2 * ∑ yg : Fin b → Bool, ‖(fourierState b).ofLp yg‖ ^ 2) *
                ‖φ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun xs _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq (x := φ)]
        _ = ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by
            simp_rw [← EuclideanSpace.norm_sq_eq (x := fourierState b), fourierState_norm, one_pow,
              mul_one]
            rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq]
    · intro x _ hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [spEmbedFourier, hx]
  have hnn : 0 ≤ ‖ψ‖ * ‖φ‖ := mul_nonneg (norm_nonneg ψ) (norm_nonneg φ)
  have hsq2 : (‖ψ‖ * ‖φ‖) ^ 2 = ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by ring
  nlinarith [norm_nonneg (spEmbedFourier ψ φ), hnn, hsq2]

/-- The `n + 1`-stage catalyst state-preparation circuit (`n` `Y`-rotation multiplexers followed by
1 final phase multiplexer on the clean flag qubit) with arbitrary level-by-level dirty schedule
`ls : Fin (n + 1) → ℕ`. -/
noncomputable def statePrepCatalyst {n b lMax : ℕ} (ψ : Qubits n)
    (ls : Fin (n + 1) → ℕ)
    (hls_w : ∀ w : Fin n, ls w.castSucc ≤ w.1)
    (hls_n : ls (Fin.last n) ≤ n)
    (hls_M : ∀ w : Fin (n + 1), ls w ≤ lMax) :
    LayeredCircuit (spTotalQubits n b lMax) :=
  let yStages : List (LayeredCircuit (spTotalQubits n b lMax)) :=
    (List.finRange n).map fun w ↦
      let W := spLevelWires (n := n) (b := b) (lMax := lMax) w.1 (ls w.castSucc)
        (Nat.le_of_lt w.2) (hls_w w) (hls_M w.castSucc) (spSysWire w)
        (fun j h ↦ by have := congrArg Fin.val h; simp [spSysWire] at this; omega)
        (fun q hq h ↦ by have := congrArg Fin.val h; simp [spSysWire] at this; omega)
      yRotMultiplexerCircuit W (fun idx ↦
        if h : idx < 2 ^ w.1 then treeAngle ψ w.2 (spNatToBits w.1 idx) else 0)
  let Wf := spLevelWires (n := n) (b := b) (lMax := lMax) n (ls (Fin.last n))
    le_rfl hls_n (hls_M (Fin.last n)) spFlagWire
    (fun j h ↦ by have := congrArg Fin.val h; simp [spFlagWire, spSysWire] at this; omega)
    (fun q hq h ↦ by have := congrArg Fin.val h; simp [spFlagWire] at this; omega)
  let phaseStage := phaseMultiplexerCircuit Wf (fun idx ↦
    if idx < 2 ^ n then finalPhase ψ (spNatToBits n idx) / (2 * π) else 0)
  (LayeredCircuit.appendList yStages).append phaseStage

theorem statePrepCatalyst_tCount_le {n b lMax : ℕ} (ψ : Qubits n)
    (ls : Fin (n + 1) → ℕ)
    (hls_w : ∀ w : Fin n, ls w.castSucc ≤ w.1)
    (hls_n : ls (Fin.last n) ≤ n)
    (hls_M : ∀ w : Fin (n + 1), ls w ≤ lMax) :
    (statePrepCatalyst (b := b) (lMax := lMax) ψ ls hls_w hls_n hls_M).tCount ≤
      (∑ w : Fin n,
        (2 * (16 * (selectBlocks (2 ^ w.1) (ls w.castSucc) + (w.1 - ls w.castSucc)) +
          16 * b * (2 ^ (ls w.castSucc) - 1)) + 8 * (b - 1))) +
      (2 * (16 * (selectBlocks (2 ^ n) (ls (Fin.last n)) + (n - ls (Fin.last n))) +
        16 * b * (2 ^ (ls (Fin.last n)) - 1)) + 8 * (b - 1)) := by
  simp only [statePrepCatalyst, LayeredCircuit.tCount_append, LayeredCircuit.tCount_appendList,
    List.map_map, Function.comp_def]
  refine add_le_add ?_ (phaseMultiplexerCircuit_tCount_le ..)
  rw [← Fin.sum_univ_def]
  exact Finset.sum_le_sum fun w _ ↦ yRotMultiplexerCircuit_tCount_le ..

/-- **Exact catalyst error theorem (`main.tex:324, 751`)**: for any unit target `ψ : Qubits n` and
any dirty-register state `φ_dirty`, `statePrepCatalyst` prepares `|ψ⟩ ⊗ |ℱ_b⟩ ⊗ |0⟩ ⊗ |φ_dirty⟩`
to `L²` error at most `(n + 1) * (2π / 2^b) * ‖φ_dirty‖` with zero global phase. -/
theorem statePrepCatalyst_error_le {n b lMax : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (ls : Fin (n + 1) → ℕ)
    (hls_w : ∀ w : Fin n, ls w.castSucc ≤ w.1)
    (hls_n : ls (Fin.last n) ≤ n)
    (hls_M : ∀ w : Fin (n + 1), ls w ≤ lMax)
    (φ : Qubits (b * 2 ^ lMax)) :
    ‖(statePrepCatalyst (b := b) (lMax := lMax) ψ ls hls_w hls_n hls_M).eval
        (spEmbedFourier (ket (fun _ ↦ false)) φ) -
      spEmbedFourier ψ φ‖ ≤
      ((n + 1 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b) * ‖φ‖ := by
  let yStage (w : Fin n) : LayeredCircuit (spTotalQubits n b lMax) :=
    let W := spLevelWires (n := n) (b := b) (lMax := lMax) w.1 (ls w.castSucc)
      (Nat.le_of_lt w.2) (hls_w w) (hls_M w.castSucc) (spSysWire w)
      (fun j h ↦ by have := congrArg Fin.val h; simp [spSysWire] at this; omega)
      (fun q hq h ↦ by have := congrArg Fin.val h; simp [spSysWire] at this; omega)
    yRotMultiplexerCircuit W (fun idx ↦
      if h : idx < 2 ^ w.1 then treeAngle ψ w.2 (spNatToBits w.1 idx) else 0)
  -- Single Y-stage error `‖yStage w (spEmbedFourier |ψ_w⟩ φ) - spEmbedFourier |ψ_{w+1}⟩ φ‖`.
  have hYstep : ∀ w : Fin n,
      ‖(yStage w).eval (spEmbedFourier (treeState ψ w.1 (Nat.le_of_lt w.2)) φ) -
        spEmbedFourier (treeState ψ (w.1 + 1) w.2) φ‖ ≤
        (2 * π / (2 : ℝ) ^ b) * ‖φ‖ := by
    intro w
    set W := spLevelWires (n := n) (b := b) (lMax := lMax) w.1 (ls w.castSucc)
      (Nat.le_of_lt w.2) (hls_w w) (hls_M w.castSucc) (spSysWire w)
      (fun j h ↦ by have := congrArg Fin.val h; simp [spSysWire] at this; omega)
      (fun q hq h ↦ by have := congrArg Fin.val h; simp [spSysWire] at this; omega)
    set θf : ℕ → ℝ := fun idx ↦
      if h : idx < 2 ^ w.1 then treeAngle ψ w.2 (spNatToBits w.1 idx) else 0
    -- Compute `(yStage w).eval (spEmbedFourier |ψ_w⟩ φ) = spEmbedFourier ψ'_next φ` explicitly!
    let αOf (y : Fin w.1 → Bool) : ℝ :=
      2 * π * (angleTruncation b (-(treeAngle ψ w.2 y) / (2 * π)) : ℝ) / (2 : ℝ) ^ b
    let ψ_next : Qubits n := WithLp.toLp 2 fun xs ↦
      if ∀ j : Fin n, w.1 + 1 ≤ j.1 → xs j = false then
        let pref : Fin w.1 → Bool := fun j ↦ xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩
        (Real.sqrt (prefixProb ψ (Nat.le_of_lt w.2) pref) : ℂ) *
          (if xs w then (Real.sin (-(αOf pref)) : ℂ) else (Real.cos (-(αOf pref)) : ℂ))
      else 0
    have hy_eval : (yStage w).eval (spEmbedFourier (treeState ψ w.1 (Nat.le_of_lt w.2)) φ) =
        spEmbedFourier ψ_next φ := by
      rw [spEmbedFourier_eq_sum (treeState ψ w.1 (Nat.le_of_lt w.2)) φ,
        spEmbedFourier_eq_sum ψ_next φ, map_sum]
      have hterm : ∀ xs : Fin n → Bool,
          (yStage w).eval (∑ xd : Fin (b * 2 ^ lMax) → Bool,
            ((treeState ψ w.1 (Nat.le_of_lt w.2)).ofLp xs * φ.ofLp xd) •
              fourierOnReg spGradWire (spBasisState xs xd)) =
          if ∀ j : Fin n, w.1 ≤ j.1 → xs j = false then
            let pref : Fin w.1 → Bool :=
              fun j ↦ xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩
            ∑ xd : Fin (b * 2 ^ lMax) → Bool,
              ((Real.sqrt (prefixProb ψ (Nat.le_of_lt w.2) pref) : ℂ) * φ.ofLp xd) •
                (((Real.cos (-(αOf pref)) : ℝ) : ℂ) •
                    fourierOnReg spGradWire (spBasisState xs xd) +
                 ((Real.sin (-(αOf pref)) : ℝ) : ℂ) •
                    fourierOnReg spGradWire (spBasisState (Function.update xs w true) xd))
          else 0 := by
        intro xs
        by_cases hcond : ∀ j : Fin n, w.1 ≤ j.1 → xs j = false
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), map_sum]
          refine Finset.sum_congr rfl fun xd _ ↦ ?_
          rw [map_smul, treeState_apply, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          congr 1
          have hzw : spBasisState (b := b) (lMax := lMax) xs xd W.z = false := by
            simp [W, spLevelWires, spBasisState, spSysWire, w.2, hcond w le_rfl]
          have hanc : ∀ j, spBasisState (b := b) (lMax := lMax) xs xd (W.sel.anc j) = false := by
            intro j; simp only [W, spLevelWires, spBasisState, spSelAncWire]
            split_ifs
            · omega
            · omega
            · rfl
          have hout : ∀ j, spBasisState (b := b) (lMax := lMax) xs xd (W.sel.out j) = false := by
            intro j; simp only [W, spLevelWires, spBasisState, spAngWire]
            split_ifs
            · omega
            · omega
            · rfl
          have hcarry : ∀ j, spBasisState (b := b) (lMax := lMax) xs xd (W.carry j) = false := by
            intro j; simp only [W, spLevelWires, spBasisState, spCarryWire]
            split_ifs
            · omega
            · omega
            · rfl
          have hidx_eq : (fun j : Fin w.1 ↦ spBasisState (b := b) (lMax := lMax) xs xd
              (W.sel.idx j)) =
              (fun j : Fin w.1 ↦ xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩) := by
            funext j; simp [W, spLevelWires, spBasisState, spSysWire,
              Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)]
          have hθ_val : θf (bitsToNat (fun j ↦ spBasisState (b := b) (lMax := lMax) xs xd
              (W.sel.idx j))) =
              treeAngle ψ w.2 (fun j : Fin w.1 ↦
                xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩) := by
            rw [hidx_eq]
            simp only [θf, bitsToNat_lt, ↓reduceDIte]
            congr 1; funext j
            simp only [spNatToBits_apply]
            have htb : ∀ k (u : Fin k → Bool) (i : Fin k), Nat.testBit (bitsToNat u) i.1 = u i := by
              intro k; induction k with
              | zero => intro _ i; exact Fin.elim0 i
              | succ k ih =>
                intro u i; rw [bitsToNat_eq_sum, Fin.sum_univ_succ]
                have hrest : (∑ t : Fin k, if u t.succ then 2 ^ (t.succ : ℕ) else 0) =
                    2 * bitsToNat (fun t : Fin k ↦ u t.succ) := by
                  rw [bitsToNat_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
                  simp only [Fin.val_succ, pow_succ']; split_ifs <;> ring
                rw [hrest]; refine Fin.cases ?_ ?_ i
                · simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]; cases u 0 <;> simp
                · intro t; simp only [Fin.val_succ, Fin.val_zero, pow_zero, Nat.testBit_succ]
                  have hdiv : ((if u 0 then 1 else 0) +
                      2 * bitsToNat (fun s : Fin k ↦ u s.succ)) / 2 =
                      bitsToNat (fun s : Fin k ↦ u s.succ) := by
                    cases u 0 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
                  rw [hdiv]; exact ih (fun s ↦ u s.succ) t
            exact htb w.1 _ j
          have hupd_b : Function.update (spBasisState (b := b) (lMax := lMax) xs xd) W.z true =
              spBasisState (Function.update xs w true) xd := by
            funext q
            by_cases hqw : q = spSysWire w
            · subst hqw; simp [W, spLevelWires, spBasisState, spSysWire, w.2]
            · simp only [W, spLevelWires, Function.update_of_ne hqw, spBasisState]
              split_ifs with h1 h2
              · have hne : (⟨q.1, h1⟩ : Fin n) ≠ w := fun h ↦
                  hqw (Fin.ext (by simp [spSysWire, ← congrArg Fin.val h]))
                simp [Function.update_of_ne hne]
              · rfl
              · rfl
          have hev := yRotMultiplexerCircuit_eval_fourier_zero W θf
            (spBasisState xs xd) hzw hanc hout hcarry
          dsimp only at hev
          rw [hθ_val, hupd_b] at hev
          exact hev
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          have hzero : ∀ xd, ((treeState ψ w.1 (Nat.le_of_lt w.2)).ofLp xs * φ.ofLp xd) = 0 := by
            intro xd; rw [treeState_apply, ite_eq_right_of_eq_false _ _ (eq_false hcond)]; simp
          simp [hzero]
      simp_rw [hterm]
      -- Re-index the RHS sum over `xs` by splitting on `xs w = false` vs `xs w = true`!
      set S0 : Finset (Fin n → Bool) :=
        Finset.univ.filter fun xs ↦ ∀ j : Fin n, w.1 ≤ j.1 → xs j = false
      set S1 : Finset (Fin n → Bool) := Finset.univ.filter fun xs ↦
        xs w = true ∧ ∀ j : Fin n, w.1 + 1 ≤ j.1 → xs j = false
      have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun xs h0 h1 ↦ by
        have := (Finset.mem_filter.mp h0).2 w le_rfl
        have := (Finset.mem_filter.mp h1).2.1
        simp_all
      have hlhs : ∑ xs : Fin n → Bool,
          (if ∀ j : Fin n, w.1 ≤ j.1 → xs j = false then
            let pref : Fin w.1 → Bool :=
              fun j ↦ xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩
            ∑ xd : Fin (b * 2 ^ lMax) → Bool,
              ((Real.sqrt (prefixProb ψ (Nat.le_of_lt w.2) pref) : ℂ) * φ.ofLp xd) •
                (((Real.cos (-(αOf pref)) : ℝ) : ℂ) •
                    fourierOnReg spGradWire (spBasisState xs xd) +
                 ((Real.sin (-(αOf pref)) : ℝ) : ℂ) •
                    fourierOnReg spGradWire (spBasisState (Function.update xs w true) xd))
          else 0) =
          (∑ xs ∈ S0, ∑ xd : Fin (b * 2 ^ lMax) → Bool,
            (ψ_next.ofLp xs * φ.ofLp xd) • fourierOnReg spGradWire (spBasisState xs xd)) +
          (∑ xs ∈ S1, ∑ xd : Fin (b * 2 ^ lMax) → Bool,
            (ψ_next.ofLp xs * φ.ofLp xd) • fourierOnReg spGradWire (spBasisState xs xd)) := by
        rw [← Finset.sum_filter]
        have hsplit : ∀ xs ∈ S0,
            (∑ xd : Fin (b * 2 ^ lMax) → Bool,
              ((Real.sqrt (prefixProb ψ (Nat.le_of_lt w.2)
                (fun j : Fin w.1 ↦ xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩)) : ℂ) *
                φ.ofLp xd) •
                (((Real.cos (-(αOf (fun j : Fin w.1 ↦
                    xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩))) : ℝ) : ℂ) •
                    fourierOnReg spGradWire (spBasisState xs xd) +
                 ((Real.sin (-(αOf (fun j : Fin w.1 ↦
                    xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩))) : ℝ) : ℂ) •
                    fourierOnReg spGradWire (spBasisState (Function.update xs w true) xd))) =
            (∑ xd : Fin (b * 2 ^ lMax) → Bool,
              (ψ_next.ofLp xs * φ.ofLp xd) • fourierOnReg spGradWire (spBasisState xs xd)) +
            (∑ xd : Fin (b * 2 ^ lMax) → Bool,
              (ψ_next.ofLp (Function.update xs w true) * φ.ofLp xd) •
                fourierOnReg spGradWire (spBasisState (Function.update xs w true) xd)) := by
          intro xs hxs
          have hcond0 := (Finset.mem_filter.mp hxs).2
          have hcond1 : ∀ j : Fin n, w.1 + 1 ≤ j.1 → xs j = false := fun j hj ↦ hcond0 j (by omega)
          have hcond1u : ∀ j : Fin n, w.1 + 1 ≤ j.1 → Function.update xs w true j = false := by
            intro j hj
            have hne : j ≠ w := fun h ↦ by subst h; omega
            rw [Function.update_of_ne hne]; exact hcond0 j (by omega)
          have hprefu : (fun j : Fin w.1 ↦ Function.update xs w true
              ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩) =
              (fun j : Fin w.1 ↦ xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩) := by
            funext j
            have hne : (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩ : Fin n) ≠ w :=
              fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
            rw [Function.update_of_ne hne]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun xd _ ↦ ?_
          rw [smul_add, smul_smul, smul_smul]
          congr 1
          · congr 1
            dsimp only [ψ_next]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond1), hcond0 w le_rfl]
            simp only [Bool.false_eq_true, ↓reduceIte]
            ring
          · congr 1
            dsimp only [ψ_next]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond1u), Function.update_self]
            simp only [↓reduceIte, hprefu]
            ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_bij (fun xs _ ↦ Function.update xs w true) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro xs hxs
          have hcond0 := (Finset.mem_filter.mp hxs).2
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
          intro j hj
          have hne : j ≠ w := fun h ↦ by subst h; omega
          rw [Function.update_of_ne hne]; exact hcond0 j (by omega)
        · intro x₁ hx₁ x₂ hx₂ heq
          funext j
          by_cases hj : j = w
          · subst hj; exact ((Finset.mem_filter.mp hx₁).2 j le_rfl).trans
              ((Finset.mem_filter.mp hx₂).2 j le_rfl).symm
          · have := congrFun heq j; simpa [Function.update_of_ne hj] using this
        · intro xs hxs
          obtain ⟨hxsw, hcond1⟩ := (Finset.mem_filter.mp hxs).2
          refine ⟨Function.update xs w false, ?_, ?_⟩
          · simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
            intro j hj
            by_cases hjw : j = w
            · subst hjw; simp
            · rw [Function.update_of_ne hjw]; exact hcond1 j (by omega)
          · funext j; by_cases hj : j = w
            · subst hj; simp [hxsw]
            · simp [Function.update_of_ne hj]
      rw [hlhs, ← Finset.sum_union hdisj]
      refine Finset.sum_subset (Finset.subset_univ _) fun xs _ hxs ↦ ?_
      have hnot : ¬∀ j : Fin n, w.1 + 1 ≤ j.1 → xs j = false := by
        intro h; apply hxs
        rw [Finset.mem_union]
        cases hxsw : xs w
        · left; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj
          by_cases hjw : j = w
          · subst hjw; exact hxsw
          · exact h j (by omega)
        · right; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hxsw, h⟩
      refine Finset.sum_eq_zero fun xd _ ↦ ?_
      dsimp only [ψ_next]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul, zero_smul]
    rw [hy_eval]
    have hsub : spEmbedFourier ψ_next φ - spEmbedFourier (treeState ψ (w.1 + 1) w.2) φ =
        spEmbedFourier (ψ_next - treeState ψ (w.1 + 1) w.2) φ := by
      ext x
      simp only [spEmbedFourier, WithLp.ofLp_sub, Pi.sub_apply]
      split_ifs <;> ring
    rw [hsub, norm_spEmbedFourier]
    -- Bound `‖ψ_next - treeState ψ (w.1 + 1) w.2‖ ≤ 2π / 2^b`!
    have hdiff_le : ‖ψ_next - treeState ψ (w.1 + 1) w.2‖ ≤ 2 * π / (2 : ℝ) ^ b := by
      have hsq : ‖ψ_next - treeState ψ (w.1 + 1) w.2‖ ^ 2 ≤ (2 * π / (2 : ℝ) ^ b) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        set S : Finset (Fin n → Bool) := Finset.univ.filter fun xs ↦
          ∀ j : Fin n, w.1 + 1 ≤ j.1 → xs j = false
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · have hbij : ∑ xs ∈ S, ‖(ψ_next - treeState ψ (w.1 + 1) w.2).ofLp xs‖ ^ 2 =
              ∑ y : Fin w.1 → Bool, ∑ bit : Bool,
                prefixProb ψ (Nat.le_of_lt w.2) y *
                  (if bit then (Real.sin (-(αOf y)) - Real.sin (treeAngle ψ w.2 y)) ^ 2
                   else (Real.cos (-(αOf y)) - Real.cos (treeAngle ψ w.2 y)) ^ 2) := by
            rw [← Fintype.sum_prod_type']
            refine Finset.sum_bij (fun xs _ ↦
                (fun j : Fin w.1 ↦ xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩, xs w))
              (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
            · intro x₁ hx₁ x₂ hx₂ heq
              obtain ⟨hp, hb⟩ := Prod.mk.inj heq
              funext j
              by_cases hj : j.1 < w.1
              · exact congrFun hp ⟨j.1, hj⟩
              · by_cases hjw : j = w
                · subst hjw; exact hb
                · exact ((Finset.mem_filter.mp hx₁).2 j (by omega)).trans
                    ((Finset.mem_filter.mp hx₂).2 j (by omega)).symm
            · intro ⟨y, bit⟩ _
              refine ⟨fun j ↦ if h : j.1 < w.1 then y ⟨j.1, h⟩ else if j = w then bit else false,
                ?_, ?_⟩
              · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                intro j hj
                have h1 : ¬(j.1 < w.1) := by omega
                have h2 : j ≠ w := fun h ↦ by subst h; omega
                simp [h1, h2]
              · refine Prod.ext ?_ ?_
                · funext j; simp [j.2]
                · simp
            · intro xs hxs
              have hcond := (Finset.mem_filter.mp hxs).2
              set pref : Fin w.1 → Bool :=
                fun j ↦ xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩
              have hsnoc : (fun j : Fin (w.1 + 1) ↦ xs ⟨j.1, Nat.lt_of_lt_of_le j.2 w.2⟩) =
                  snocBit pref (xs w) := by
                funext j; simp only [snocBit_apply]; split_ifs with hj
                · rfl
                · congr 1; exact Fin.ext (by dsimp only; omega)
              rw [WithLp.ofLp_sub, Pi.sub_apply, treeState_apply,
                ite_eq_left_of_eq_true _ _ (eq_true hcond), hsnoc]
              dsimp only [ψ_next]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
              cases hxw : xs w
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [← sqrt_prefixProb_mul_cos_treeAngle ψ w.2 pref,
                  Complex.ofReal_mul, ← mul_sub, norm_mul, ← Complex.ofReal_sub,
                  Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs,
                  Real.sq_sqrt (prefixProb_nonneg ψ (Nat.le_of_lt w.2) pref)]
              · simp only [↓reduceIte]
                rw [← sqrt_prefixProb_mul_sin_treeAngle ψ w.2 pref,
                  Complex.ofReal_mul, ← mul_sub, norm_mul, ← Complex.ofReal_sub,
                  Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs,
                  Real.sq_sqrt (prefixProb_nonneg ψ (Nat.le_of_lt w.2) pref)]
          rw [hbij]
          calc ∑ y : Fin w.1 → Bool, ∑ bit : Bool,
                  prefixProb ψ (Nat.le_of_lt w.2) y *
                    (if bit then (Real.sin (-(αOf y)) - Real.sin (treeAngle ψ w.2 y)) ^ 2
                     else (Real.cos (-(αOf y)) - Real.cos (treeAngle ψ w.2 y)) ^ 2)
              = ∑ y : Fin w.1 → Bool, prefixProb ψ (Nat.le_of_lt w.2) y *
                  ((Real.cos (-(αOf y)) - Real.cos (treeAngle ψ w.2 y)) ^ 2 +
                   (Real.sin (-(αOf y)) - Real.sin (treeAngle ψ w.2 y)) ^ 2) := by
                refine Finset.sum_congr rfl fun y _ ↦ by
                  rw [Fintype.sum_bool]; simp; ring
            _ ≤ ∑ y : Fin w.1 → Bool, prefixProb ψ (Nat.le_of_lt w.2) y *
                  (2 * π / (2 : ℝ) ^ b) ^ 2 := by
                refine Finset.sum_le_sum fun y _ ↦
                  mul_le_mul_of_nonneg_left (cos_sin_angleTruncation_err_sq b (treeAngle ψ w.2 y))
                    (prefixProb_nonneg ψ (Nat.le_of_lt w.2) y)
            _ = (∑ y : Fin w.1 → Bool, prefixProb ψ (Nat.le_of_lt w.2) y) *
                  (2 * π / (2 : ℝ) ^ b) ^ 2 := by rw [Finset.sum_mul]
            _ = (2 * π / (2 : ℝ) ^ b) ^ 2 := by
                have hsum1 : ∑ y : Fin w.1 → Bool, prefixProb ψ (Nat.le_of_lt w.2) y = 1 := by
                  have h2 : ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
                    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
                  rw [← h2]
                  simp only [prefixProb_eq_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  rw [Finset.sum_eq_single (fun j : Fin w.1 ↦
                      x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩)]
                  · simp
                  · intro y _ hy
                    have hne : ¬∀ j : Fin w.1,
                        x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩ = y j :=
                      fun h ↦ hy (funext fun j ↦ (h j).symm)
                    simp [hne]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                rw [hsum1, one_mul]
        · intro xs _ hxs
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxs
          rw [WithLp.ofLp_sub, Pi.sub_apply, treeState_apply,
            ite_eq_right_of_eq_false _ _ (eq_false hxs)]
          dsimp only [ψ_next]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hxs), sub_self, norm_zero,
            zero_pow two_ne_zero]
      nlinarith [norm_nonneg (ψ_next - treeState ψ (w.1 + 1) w.2),
        show (0 : ℝ) ≤ 2 * π / (2 : ℝ) ^ b by positivity]
    exact mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg φ)
  -- Telescope the first `n` Y-rotation stages by induction on `k ≤ n`.
  have hY_ind : ∀ k (hk : k ≤ n),
      ‖(LayeredCircuit.appendList (((List.finRange n).take k).map yStage)).eval
          (spEmbedFourier (ket (fun _ ↦ false)) φ) -
        spEmbedFourier (treeState ψ k hk) φ‖ ≤ (k : ℝ) * (2 * π / (2 : ℝ) ^ b) * ‖φ‖ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [List.take_zero, List.map_nil, LayeredCircuit.appendList_nil, LayeredCircuit.eval_empty,
        treeState_zero ψ hψ, sub_self, norm_zero]
      simp
    | succ k ih =>
      intro hk
      have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [htake, List.map_append, List.map_singleton, LayeredCircuit.eval_appendList,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ← LayeredCircuit.eval_appendList]
      set Ck := LayeredCircuit.appendList (((List.finRange n).take k).map yStage)
      have htri : (yStage ⟨k, hk⟩).eval (Ck.eval (spEmbedFourier (ket (fun _ ↦ false)) φ)) -
          spEmbedFourier (treeState ψ (k + 1) hk) φ =
          (yStage ⟨k, hk⟩).eval (Ck.eval (spEmbedFourier (ket (fun _ ↦ false)) φ) -
            spEmbedFourier (treeState ψ k (Nat.le_of_succ_le hk)) φ) +
          ((yStage ⟨k, hk⟩).eval (spEmbedFourier (treeState ψ k (Nat.le_of_succ_le hk)) φ) -
            spEmbedFourier (treeState ψ (k + 1) hk) φ) := by
        rw [map_sub]; abel
      rw [htri]
      calc ‖(yStage ⟨k, hk⟩).eval (Ck.eval (spEmbedFourier (ket (fun _ ↦ false)) φ) -
              spEmbedFourier (treeState ψ k (Nat.le_of_succ_le hk)) φ) +
            ((yStage ⟨k, hk⟩).eval (spEmbedFourier (treeState ψ k (Nat.le_of_succ_le hk)) φ) -
              spEmbedFourier (treeState ψ (k + 1) hk) φ)‖
          ≤ ‖(yStage ⟨k, hk⟩).eval (Ck.eval (spEmbedFourier (ket (fun _ ↦ false)) φ) -
              spEmbedFourier (treeState ψ k (Nat.le_of_succ_le hk)) φ)‖ +
            ‖(yStage ⟨k, hk⟩).eval (spEmbedFourier (treeState ψ k (Nat.le_of_succ_le hk)) φ) -
              spEmbedFourier (treeState ψ (k + 1) hk) φ‖ := norm_add_le _ _
        _ = ‖Ck.eval (spEmbedFourier (ket (fun _ ↦ false)) φ) -
              spEmbedFourier (treeState ψ k (Nat.le_of_succ_le hk)) φ‖ +
            ‖(yStage ⟨k, hk⟩).eval (spEmbedFourier (treeState ψ k (Nat.le_of_succ_le hk)) φ) -
              spEmbedFourier (treeState ψ (k + 1) hk) φ‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ (k : ℝ) * (2 * π / (2 : ℝ) ^ b) * ‖φ‖ + (2 * π / (2 : ℝ) ^ b) * ‖φ‖ :=
            add_le_add (ih (Nat.le_of_succ_le hk)) (hYstep ⟨k, hk⟩)
        _ = ((k + 1 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b) * ‖φ‖ := by push_cast; ring
  have hY_full := hY_ind n le_rfl
  rw [List.take_of_length_le (by simp)] at hY_full
  -- Final phase stage error `≤ (2π / 2^b) * ‖φ‖`!
  set Wf := spLevelWires (n := n) (b := b) (lMax := lMax) n (ls (Fin.last n))
    le_rfl hls_n (hls_M (Fin.last n)) spFlagWire
    (fun j h ↦ by have := congrArg Fin.val h; simp [spFlagWire, spSysWire] at this; omega)
    (fun q hq h ↦ by have := congrArg Fin.val h; simp [spFlagWire] at this; omega)
  set phaseStage := phaseMultiplexerCircuit Wf (fun idx ↦
    if idx < 2 ^ n then finalPhase ψ (spNatToBits n idx) / (2 * π) else 0)
  have hPstep : ‖phaseStage.eval (spEmbedFourier (treeState ψ n le_rfl) φ) -
      spEmbedFourier ψ φ‖ ≤ (2 * π / (2 : ℝ) ^ b) * ‖φ‖ := by
    let ψ_ph : Qubits n := WithLp.toLp 2 fun xs ↦
      (treeState ψ n le_rfl).ofLp xs *
        Complex.exp (2 * (π : ℂ) * Complex.I *
          ((angleTruncation b (finalPhase ψ xs / (2 * π)) : ℝ) / (2 : ℝ) ^ b : ℝ))
    have hp_eval : phaseStage.eval (spEmbedFourier (treeState ψ n le_rfl) φ) =
        spEmbedFourier ψ_ph φ := by
      rw [spEmbedFourier_eq_sum (treeState ψ n le_rfl) φ, spEmbedFourier_eq_sum ψ_ph φ, map_sum]
      refine Finset.sum_congr rfl fun xs _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun xd _ ↦ ?_
      rw [map_smul]
      have hanc : ∀ j, spBasisState (b := b) (lMax := lMax) xs xd (Wf.sel.anc j) = false := by
        intro j; simp only [Wf, spLevelWires, spBasisState, spSelAncWire]
        split_ifs
        · omega
        · omega
        · rfl
      have hout : ∀ j, spBasisState (b := b) (lMax := lMax) xs xd (Wf.sel.out j) = false := by
        intro j; simp only [Wf, spLevelWires, spBasisState, spAngWire]
        split_ifs
        · omega
        · omega
        · rfl
      have hcarry : ∀ j, spBasisState (b := b) (lMax := lMax) xs xd (Wf.carry j) = false := by
        intro j; simp only [Wf, spLevelWires, spBasisState, spCarryWire]
        split_ifs
        · omega
        · omega
        · rfl
      have hzf : spBasisState (b := b) (lMax := lMax) xs xd Wf.z = false := by
        simp only [Wf, spLevelWires, spBasisState, spFlagWire]
        split_ifs
        · omega
        · omega
        · rfl
      have hidx_eq : (fun j : Fin n ↦ spBasisState (b := b) (lMax := lMax) xs xd (Wf.sel.idx j)) =
          xs := by
        funext j; simp [Wf, spLevelWires, spBasisState, spSysWire, j.2]
      have hnb : spNatToBits n (bitsToNat xs) = xs := by
        funext j; simp only [spNatToBits_apply]
        have htb : ∀ k (u : Fin k → Bool) (i : Fin k), Nat.testBit (bitsToNat u) i.1 = u i := by
          intro k; induction k with
          | zero => intro _ i; exact Fin.elim0 i
          | succ k ih =>
            intro u i; rw [bitsToNat_eq_sum, Fin.sum_univ_succ]
            have hrest : (∑ t : Fin k, if u t.succ then 2 ^ (t.succ : ℕ) else 0) =
                2 * bitsToNat (fun t : Fin k ↦ u t.succ) := by
              rw [bitsToNat_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
              simp only [Fin.val_succ, pow_succ']; split_ifs <;> ring
            rw [hrest]; refine Fin.cases ?_ ?_ i
            · simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]; cases u 0 <;> simp
            · intro t; simp only [Fin.val_succ, Fin.val_zero, pow_zero, Nat.testBit_succ]
              have hdiv : ((if u 0 then 1 else 0) +
                  2 * bitsToNat (fun s : Fin k ↦ u s.succ)) / 2 =
                  bitsToNat (fun s : Fin k ↦ u s.succ) := by
                cases u 0 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              rw [hdiv]; exact ih (fun s ↦ u s.succ) t
        exact htb n xs j
      have hev := phaseMultiplexerCircuit_eval_fourier Wf
        (fun idx ↦ if idx < 2 ^ n then finalPhase ψ (spNatToBits n idx) / (2 * π) else 0)
        (spBasisState xs xd) hanc hout hcarry
      dsimp only [phaseStage]
      rw [show fourierOnReg spGradWire (spBasisState xs xd) =
          fourierOnReg Wf.grad (spBasisState xs xd) from rfl, hev]
      simp only [hzf, hidx_eq, bitsToNat_lt, hnb, Bool.false_eq_true, ↓reduceIte, one_mul,
        smul_smul, ψ_ph]
      congr 1
      rw [show (2 * (π : ℂ) * Complex.I *
            (angleTruncation b (finalPhase ψ xs / (2 * π)) : ℂ) / (2 ^ b : ℂ)) =
          2 * (π : ℂ) * Complex.I *
            ((angleTruncation b (finalPhase ψ xs / (2 * π)) : ℝ) / (2 : ℝ) ^ b : ℝ) by
          push_cast; ring]
      ring
    rw [hp_eval]
    have hsub : spEmbedFourier ψ_ph φ - spEmbedFourier ψ φ = spEmbedFourier (ψ_ph - ψ) φ := by
      ext x; simp only [spEmbedFourier, WithLp.ofLp_sub, Pi.sub_apply]; split_ifs <;> ring
    rw [hsub, norm_spEmbedFourier]
    have hdiff_le : ‖ψ_ph - ψ‖ ≤ 2 * π / (2 : ℝ) ^ b := by
      have hsq : ‖ψ_ph - ψ‖ ^ 2 ≤ (2 * π / (2 : ℝ) ^ b) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ xs : Fin n → Bool,
            ‖(ψ_ph - ψ).ofLp xs‖ ^ 2 ≤ ‖ψ.ofLp xs‖ ^ 2 * (2 * π / (2 : ℝ) ^ b) ^ 2 := by
          intro xs
          have hfact : (ψ_ph - ψ).ofLp xs =
              (treeState ψ n le_rfl).ofLp xs *
                (Complex.exp (2 * (π : ℂ) * Complex.I *
                    ((angleTruncation b (finalPhase ψ xs / (2 * π)) : ℝ) / (2 : ℝ) ^ b : ℝ)) -
                  Complex.exp (Complex.I * (finalPhase ψ xs : ℂ))) := by
            rw [WithLp.ofLp_sub, Pi.sub_apply, ← treeState_full_mul_exp_finalPhase ψ xs]
            dsimp only [ψ_ph]; ring
          rw [hfact, norm_mul, mul_pow]
          have hts : ‖(treeState ψ n le_rfl).ofLp xs‖ ^ 2 = ‖ψ.ofLp xs‖ ^ 2 := by
            rw [treeState_apply]
            have hcond : ∀ j : Fin n, n ≤ j.1 → xs j = false :=
              fun j hj ↦ absurd hj (not_le_of_gt j.2)
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), prefixProb_full,
              Real.sqrt_sq (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (norm_nonneg _)]
          rw [hts]
          have hexp_eq : Complex.exp (Complex.I * (finalPhase ψ xs : ℂ)) =
              Complex.exp (2 * (π : ℂ) * Complex.I * ((finalPhase ψ xs / (2 * π) : ℝ) : ℂ)) := by
            congr 1
            have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
            push_cast; field_simp [hpi]
          rw [hexp_eq, norm_sub_rev]
          have hle := norm_exp_angleTruncation_sub_le b (finalPhase ψ xs / (2 * π))
          have hle2 : ‖Complex.exp (2 * (π : ℂ) * Complex.I *
              ((finalPhase ψ xs / (2 * π) : ℝ) : ℂ)) -
              Complex.exp (2 * (π : ℂ) * Complex.I *
                ((angleTruncation b (finalPhase ψ xs / (2 * π)) : ℝ) / (2 : ℝ) ^ b : ℝ))‖ ^ 2 ≤
              (2 * π / (2 : ℝ) ^ b) ^ 2 := by nlinarith [norm_nonneg (Complex.exp (2 * (π : ℂ) *
                Complex.I * ((finalPhase ψ xs / (2 * π) : ℝ) : ℂ)) -
                Complex.exp (2 * (π : ℂ) * Complex.I *
                  ((angleTruncation b (finalPhase ψ xs / (2 * π)) : ℝ) / (2 : ℝ) ^ b : ℝ)))]
          exact mul_le_mul_of_nonneg_left hle2 (sq_nonneg _)
        calc ∑ xs : Fin n → Bool, ‖(ψ_ph - ψ).ofLp xs‖ ^ 2
            ≤ ∑ xs : Fin n → Bool, ‖ψ.ofLp xs‖ ^ 2 * (2 * π / (2 : ℝ) ^ b) ^ 2 :=
              Finset.sum_le_sum fun xs _ ↦ hterm xs
          _ = (∑ xs : Fin n → Bool, ‖ψ.ofLp xs‖ ^ 2) * (2 * π / (2 : ℝ) ^ b) ^ 2 := by
              rw [Finset.sum_mul]
          _ = (2 * π / (2 : ℝ) ^ b) ^ 2 := by
              rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow, one_mul]
      nlinarith [norm_nonneg (ψ_ph - ψ), show (0 : ℝ) ≤ 2 * π / (2 : ℝ) ^ b by positivity]
    exact mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg φ)
  -- Final triangle inequality combining `yStages` and `phaseStage`.
  rw [statePrepCatalyst, LayeredCircuit.eval_append]
  have htri : phaseStage.eval ((LayeredCircuit.appendList ((List.finRange n).map yStage)).eval
      (spEmbedFourier (ket (fun _ ↦ false)) φ)) - spEmbedFourier ψ φ =
      phaseStage.eval ((LayeredCircuit.appendList ((List.finRange n).map yStage)).eval
        (spEmbedFourier (ket (fun _ ↦ false)) φ) - spEmbedFourier (treeState ψ n le_rfl) φ) +
      (phaseStage.eval (spEmbedFourier (treeState ψ n le_rfl) φ) - spEmbedFourier ψ φ) := by
    rw [map_sub]; abel
  rw [htri]
  calc ‖phaseStage.eval ((LayeredCircuit.appendList ((List.finRange n).map yStage)).eval
          (spEmbedFourier (ket (fun _ ↦ false)) φ) - spEmbedFourier (treeState ψ n le_rfl) φ) +
        (phaseStage.eval (spEmbedFourier (treeState ψ n le_rfl) φ) - spEmbedFourier ψ φ)‖
      ≤ ‖phaseStage.eval ((LayeredCircuit.appendList ((List.finRange n).map yStage)).eval
          (spEmbedFourier (ket (fun _ ↦ false)) φ) - spEmbedFourier (treeState ψ n le_rfl) φ)‖ +
        ‖phaseStage.eval (spEmbedFourier (treeState ψ n le_rfl) φ) - spEmbedFourier ψ φ‖ :=
        norm_add_le _ _
    _ = ‖(LayeredCircuit.appendList ((List.finRange n).map yStage)).eval
          (spEmbedFourier (ket (fun _ ↦ false)) φ) - spEmbedFourier (treeState ψ n le_rfl) φ‖ +
        ‖phaseStage.eval (spEmbedFourier (treeState ψ n le_rfl) φ) - spEmbedFourier ψ φ‖ := by
        rw [LinearIsometryEquiv.norm_map]
    _ ≤ (n : ℝ) * (2 * π / (2 : ℝ) ^ b) * ‖φ‖ + (2 * π / (2 : ℝ) ^ b) * ‖φ‖ :=
        add_le_add hY_full hPstep
    _ = ((n + 1 : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ b) * ‖φ‖ := by push_cast; ring

/-- **Exact block-unitary action of `statePrepCatalyst`**: on the catalyst subspace
`spEmbedFourier v φ`, `statePrepCatalyst` acts as an exact unitary `U : Qubits n ≃ₗᵢ[ℂ] Qubits n`
on the `n`-qubit system register tensored with the identity on the Fourier catalyst, all clean
ancillas, and all dirty qubits. -/
theorem statePrepCatalyst_exists_unitary {n b lMax : ℕ} (ψ : Qubits n)
    (ls : Fin (n + 1) → ℕ)
    (hls_w : ∀ w : Fin n, ls w.castSucc ≤ w.1)
    (hls_n : ls (Fin.last n) ≤ n)
    (hls_M : ∀ w : Fin (n + 1), ls w ≤ lMax) :
    ∃ U : Qubits n ≃ₗᵢ[ℂ] Qubits n,
      ∀ (v : Qubits n) (φ : Qubits (b * 2 ^ lMax)),
        (statePrepCatalyst (b := b) (lMax := lMax) ψ ls hls_w hls_n hls_M).eval
            (spEmbedFourier v φ) =
          spEmbedFourier (U v) φ := by
  -- Helper lifting any basis action `K : (Fin n → Bool) → Qubits n` to a linear map on `Qubits n`.
  have hlift_lin : ∀ (C : LayeredCircuit (spTotalQubits n b lMax)) (K : (Fin n → Bool) → Qubits n),
      (∀ (xs : Fin n → Bool) (xd : Fin (b * 2 ^ lMax) → Bool),
        C.eval (fourierOnReg spGradWire (spBasisState xs xd)) =
          ∑ xs' : Fin n → Bool, (K xs).ofLp xs' •
            fourierOnReg spGradWire (spBasisState xs' xd)) →
      ∃ A : Qubits n →ₗ[ℂ] Qubits n, ∀ (v : Qubits n) (φ : Qubits (b * 2 ^ lMax)),
        C.eval (spEmbedFourier v φ) = spEmbedFourier (A v) φ := by
    intro C K hK
    let A : Qubits n →ₗ[ℂ] Qubits n :=
      { toFun := fun v ↦ ∑ xs : Fin n → Bool, v.ofLp xs • K xs
        map_add' := fun u v ↦ by
          simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
            RingHom.id_apply] }
    refine ⟨A, fun v φ ↦ ?_⟩
    rw [spEmbedFourier_eq_sum v φ, spEmbedFourier_eq_sum (A v) φ]
    simp only [map_sum, map_smul, hK, Finset.smul_sum]
    have hswap : ∀ xs : Fin n → Bool,
        ∑ xd : Fin (b * 2 ^ lMax) → Bool,
          ∑ xs' : Fin n → Bool,
            (v.ofLp xs * φ.ofLp xd) • ((K xs).ofLp xs' •
              fourierOnReg spGradWire (spBasisState xs' xd)) =
        ∑ xs' : Fin n → Bool,
          ∑ xd : Fin (b * 2 ^ lMax) → Bool,
            (v.ofLp xs * (K xs).ofLp xs' * φ.ofLp xd) •
              fourierOnReg spGradWire (spBasisState xs' xd) := fun xs ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xs' _ ↦ Finset.sum_congr rfl fun xd _ ↦ ?_
      rw [smul_smul]; congr 1; ring
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xs' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xd _ ↦ ?_
    simp only [A, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.sum_smul]
  have hupd_sp : ∀ (xs : Fin n → Bool) (xd : Fin (b * 2 ^ lMax) → Bool) (w : Fin n) (bit : Bool),
      Function.update (spBasisState (b := b) (lMax := lMax) xs xd) (spSysWire w) bit =
        spBasisState (Function.update xs w bit) xd := by
    intro xs xd w bit; funext q
    by_cases hq : q = spSysWire w
    · subst hq; simp [spBasisState, spSysWire, w.2]
    · rw [Function.update_of_ne hq]; simp only [spBasisState]
      split_ifs with h1
      · have hne : (⟨q.1, h1⟩ : Fin n) ≠ w := fun h ↦ hq (Fin.ext (by simp [spSysWire, ← h]))
        rw [Function.update_of_ne hne]
      · rfl
      · rfl
  have hsum_ket : ∀ (u : Fin n → Bool) (xd : Fin (b * 2 ^ lMax) → Bool),
      (∑ xs' : Fin n → Bool, (ket u).ofLp xs' •
        fourierOnReg (m := spTotalQubits n b lMax) spGradWire (spBasisState xs' xd)) =
      fourierOnReg spGradWire (spBasisState u xd) := fun u xd ↦ by
    rw [Finset.sum_eq_single u]
    · simp [ket_apply]
    · intro xs' _ hne; simp [ket_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hY_lin : ∀ w : Fin n,
      let W := spLevelWires (n := n) (b := b) (lMax := lMax) w.1 (ls w.castSucc)
        (Nat.le_of_lt w.2) (hls_w w) (hls_M w.castSucc) (spSysWire w)
        (fun j h ↦ by have := congrArg Fin.val h; simp [spSysWire] at this; omega)
        (fun q hq h ↦ by have := congrArg Fin.val h; simp [spSysWire] at this; omega)
      let θf : ℕ → ℝ := fun idx ↦
        if h : idx < 2 ^ w.1 then treeAngle ψ w.2 (spNatToBits w.1 idx) else 0
      ∃ A : Qubits n →ₗ[ℂ] Qubits n, ∀ (v : Qubits n) (φ : Qubits (b * 2 ^ lMax)),
        (yRotMultiplexerCircuit W θf).eval (spEmbedFourier v φ) = spEmbedFourier (A v) φ := by
    intro w W θf
    let αOf (xs : Fin n → Bool) : ℝ :=
      2 * π * (angleTruncation b (-(θf (bitsToNat fun j : Fin w.1 ↦
        xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩)) / (2 * π)) : ℝ) / (2 : ℝ) ^ b
    let K : (Fin n → Bool) → Qubits n := fun xs ↦
      if xs w then
        ((-(Real.sin (-(αOf xs))) : ℝ) : ℂ) • ket (Function.update xs w false) +
          ((Real.cos (-(αOf xs)) : ℝ) : ℂ) • ket xs
      else
        ((Real.cos (-(αOf xs)) : ℝ) : ℂ) • ket xs +
          ((Real.sin (-(αOf xs)) : ℝ) : ℂ) • ket (Function.update xs w true)
    refine hlift_lin (yRotMultiplexerCircuit W θf) K fun xs xd ↦ ?_
    have hanc : ∀ j, spBasisState (b := b) (lMax := lMax) xs xd (W.sel.anc j) = false := fun j ↦ by
      simp only [W, spLevelWires, spBasisState, spSelAncWire]
      split_ifs
      · omega
      · omega
      · rfl
    have hout : ∀ j, spBasisState (b := b) (lMax := lMax) xs xd (W.sel.out j) = false := fun j ↦ by
      simp only [W, spLevelWires, spBasisState, spAngWire]
      split_ifs
      · omega
      · omega
      · rfl
    have hcarry : ∀ j, spBasisState (b := b) (lMax := lMax) xs xd (W.carry j) = false := fun j ↦ by
      simp only [W, spLevelWires, spBasisState, spCarryWire]
      split_ifs
      · omega
      · omega
      · rfl
    have hidx : (fun j : Fin w.1 ↦ spBasisState (b := b) (lMax := lMax) xs xd (W.sel.idx j)) =
        (fun j : Fin w.1 ↦ xs ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)⟩) := by
      funext j
      simp [W, spLevelWires, spBasisState, spSysWire, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt w.2)]
    have hzw : spBasisState (b := b) (lMax := lMax) xs xd W.z = xs w := by
      simp [W, spLevelWires, spBasisState, spSysWire, w.2]
    have hgrad : W.grad = spGradWire := rfl
    cases hxsw : xs w
    · have hy0 := yRotMultiplexerCircuit_eval_fourier_zero W θf (spBasisState xs xd)
        (hzw.trans hxsw) hanc hout hcarry
      rw [hidx, hgrad] at hy0
      rw [hy0]
      simp only [K, hxsw, Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib, mul_smul,
        ← Finset.smul_sum, hsum_ket, αOf, W, spLevelWires, hupd_sp]
    · have hy1 := yRotMultiplexerCircuit_eval_fourier_one W θf (spBasisState xs xd)
        (hzw.trans hxsw) hanc hout hcarry
      rw [hidx, hgrad] at hy1
      rw [hy1]
      simp only [K, hxsw, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib, mul_smul,
        ← Finset.smul_sum, hsum_ket, αOf, W, spLevelWires, hupd_sp]
  have hP_lin :
      let Wf := spLevelWires (n := n) (b := b) (lMax := lMax) n (ls (Fin.last n))
        le_rfl hls_n (hls_M (Fin.last n)) spFlagWire
        (fun j h ↦ by have := congrArg Fin.val h; simp [spFlagWire, spSysWire] at this; omega)
        (fun q hq h ↦ by have := congrArg Fin.val h; simp [spFlagWire] at this; omega)
      let θp : ℕ → ℝ := fun idx ↦
        if idx < 2 ^ n then finalPhase ψ (spNatToBits n idx) / (2 * π) else 0
      ∃ A : Qubits n →ₗ[ℂ] Qubits n, ∀ (v : Qubits n) (φ : Qubits (b * 2 ^ lMax)),
        (phaseMultiplexerCircuit Wf θp).eval (spEmbedFourier v φ) = spEmbedFourier (A v) φ := by
    intro Wf θp
    let K : (Fin n → Bool) → Qubits n := fun xs ↦
      Complex.exp (2 * (π : ℂ) * Complex.I *
        (angleTruncation b (θp (bitsToNat xs)) : ℂ) / (2 ^ b : ℂ)) • ket xs
    refine hlift_lin (phaseMultiplexerCircuit Wf θp) K fun xs xd ↦ ?_
    have hanc : ∀ j, spBasisState (b := b) (lMax := lMax) xs xd (Wf.sel.anc j) = false := fun j ↦ by
      simp only [Wf, spLevelWires, spBasisState, spSelAncWire]
      split_ifs
      · omega
      · omega
      · rfl
    have hout : ∀ j, spBasisState (b := b) (lMax := lMax) xs xd (Wf.sel.out j) = false := fun j ↦ by
      simp only [Wf, spLevelWires, spBasisState, spAngWire]
      split_ifs
      · omega
      · omega
      · rfl
    have hcarry : ∀ j, spBasisState (b := b) (lMax := lMax) xs xd (Wf.carry j) = false := fun j ↦ by
      simp only [Wf, spLevelWires, spBasisState, spCarryWire]
      split_ifs
      · omega
      · omega
      · rfl
    have hidx : (fun j : Fin n ↦
        spBasisState (b := b) (lMax := lMax) xs xd (Wf.sel.idx j)) = xs := by
      funext j; simp [Wf, spLevelWires, spBasisState, spSysWire, j.2]
    have hzf : spBasisState (b := b) (lMax := lMax) xs xd Wf.z = false := by
      simp only [Wf, spLevelWires, spBasisState]
      rw [dite_eq_right (by simp [spFlagWire]), dite_eq_right (by simp [spFlagWire]; omega)]
    have hgrad : Wf.grad = spGradWire := rfl
    have hp := phaseMultiplexerCircuit_eval_fourier Wf θp (spBasisState xs xd) hanc hout hcarry
    rw [hidx, hzf, hgrad] at hp
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hp
    rw [hp]
    simp only [K, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      hsum_ket]
  have hcomp_list : ∀ (cs : List (LayeredCircuit (spTotalQubits n b lMax))),
      (∀ C ∈ cs, ∃ A : Qubits n →ₗ[ℂ] Qubits n, ∀ (v : Qubits n) (φ : Qubits (b * 2 ^ lMax)),
        C.eval (spEmbedFourier v φ) = spEmbedFourier (A v) φ) →
      ∃ A : Qubits n →ₗ[ℂ] Qubits n, ∀ (v : Qubits n) (φ : Qubits (b * 2 ^ lMax)),
        (LayeredCircuit.appendList cs).eval (spEmbedFourier v φ) = spEmbedFourier (A v) φ := by
    intro cs
    induction cs with
    | nil =>
      intro _
      refine ⟨LinearMap.id, fun v φ ↦ ?_⟩
      simp
    | cons c rest ih =>
      intro hall
      obtain ⟨A₁, hA₁⟩ := hall c (by simp)
      obtain ⟨A₂, hA₂⟩ := ih fun C hC ↦ hall C (by simp [hC])
      refine ⟨A₂.comp A₁, fun v φ ↦ ?_⟩
      simp only [LayeredCircuit.eval_appendList, List.foldl_cons]
      rw [hA₁, ← LayeredCircuit.eval_appendList, hA₂, LinearMap.comp_apply]
  let yStages : List (LayeredCircuit (spTotalQubits n b lMax)) :=
    (List.finRange n).map fun w ↦
      let W := spLevelWires (n := n) (b := b) (lMax := lMax) w.1 (ls w.castSucc)
        (Nat.le_of_lt w.2) (hls_w w) (hls_M w.castSucc) (spSysWire w)
        (fun j h ↦ by have := congrArg Fin.val h; simp [spSysWire] at this; omega)
        (fun q hq h ↦ by have := congrArg Fin.val h; simp [spSysWire] at this; omega)
      yRotMultiplexerCircuit W (fun idx ↦
        if h : idx < 2 ^ w.1 then treeAngle ψ w.2 (spNatToBits w.1 idx) else 0)
  obtain ⟨Ay, hAy⟩ := hcomp_list yStages (by
    intro C hC
    simp only [yStages, List.mem_map] at hC
    obtain ⟨w, _, rfl⟩ := hC
    exact hY_lin w)
  obtain ⟨Ap, hAp⟩ := hP_lin
  set A : Qubits n →ₗ[ℂ] Qubits n := Ap.comp Ay
  have hA : ∀ (v : Qubits n) (φ : Qubits (b * 2 ^ lMax)),
      (statePrepCatalyst (b := b) (lMax := lMax) ψ ls hls_w hls_n hls_M).eval
          (spEmbedFourier v φ) =
        spEmbedFourier (A v) φ := fun v φ ↦ by
    rw [statePrepCatalyst, LayeredCircuit.eval_append, hAy, hAp, LinearMap.comp_apply]
  have hnorm : ∀ v : Qubits n, ‖A v‖ = ‖v‖ := fun v ↦ by
    let φ₀ : Qubits (b * 2 ^ lMax) := ket (fun _ ↦ false)
    have h1 := norm_spEmbedFourier (A v) φ₀
    have h2 := norm_spEmbedFourier v φ₀
    rw [norm_ket, mul_one] at h1 h2
    rw [← h1, ← hA v φ₀, LinearIsometryEquiv.norm_map, h2]
  have hinj : Function.Injective A := by
    intro u v huv
    have h0 : ‖A (u - v)‖ = 0 := by rw [map_sub, huv, sub_self, norm_zero]
    rw [hnorm, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  have hsurj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hinj
  refine ⟨{ toLinearEquiv := LinearEquiv.ofBijective A ⟨hinj, hsurj⟩, norm_map' := hnorm },
    fun v φ ↦ hA v φ⟩


end Papers.arxiv_1812_00954
